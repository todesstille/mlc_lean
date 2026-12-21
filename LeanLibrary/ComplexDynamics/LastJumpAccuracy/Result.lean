module

public import LeanLibrary.ComplexDynamics.LastJumpAccuracy.Improved

/-! LastJumpAccuracy — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LastJumpAccuracy

open Complex Function Set Filter Metric Topology

open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

open LeanLibrary.FullCopyMarks

open LeanLibrary.RationalSatelliteChains LeanLibrary.FixedCopyStart LeanLibrary.ReadingPhysicalMarks
open LeanLibrary.CardioidPortrait LeanLibrary.MandelbrotConnected
variable {n k b d : ℕ} {Q C w R E t B : ℝ}

open LeanLibrary.SatellitePlanes

variable {P : Plane}

open LeanLibrary.PhysicalTransfer

variable {A : System} {δ : ℝ}

open LeanLibrary.PhysicalCriterion LeanLibrary.TransferLoss
open LeanLibrary.ParentLogExpansion
variable {L M G Z D μ ρ κ T K α : ℝ} {l : ℕ}

open LeanLibrary.TerminalReciprocals

open LeanLibrary.TerminalTransfer

variable {p₀ : ℕ → ℕ} {v : ℕ → ℝ} {m : ℕ} {s : ℕ → ℝ}

open LeanLibrary.TerminalPath

open LeanLibrary.DropCover LeanLibrary.CopyLogScale

open LeanLibrary.LargeLastJump

open LeanLibrary.LevelDebits LeanLibrary.DropPredecessors LeanLibrary.RelativeAccuracy
open LeanLibrary.UniformCopyRate LeanLibrary.CopyDiameterLimit LeanLibrary.LastBlockJump
variable {q : ℕ → ℝ}

/-- Conversion of any relative accuracy estimate into a physical
logarithmic error. No choice of a coherent sequence s is required. -/
theorem error_from_ratio (e : Estimates P.sectors n s A.R A.E A.t)
    (hu : |Real.log (diam (levelLocus P.sectors n) / s (n+1))| ≤ G) :
    |Real.log (diam (levelLocus P.sectors n)) + 2*mass P.q (n+1)| ≤
      G + Real.log 35 + 32/A.R * ((n:ℝ)+1) + Real.log (P.q 0) := by
  have hh := scale_log e (by omega : 0 < n+1) le_rfl
  have ht : ∑ k ∈ Finset.range (n+1), 1/P.q k ≤ (n:ℝ)+1 := by
    simpa using Finset.sum_le_card_nsmul (Finset.range (n+1)) (fun k => 1/P.q k) 1
      (fun k _ => div_le_self zero_le_one (P.q_one _))
  have hc := mul_le_mul_of_nonneg_left ht (div_pos (by norm_num : (0:ℝ)<32) A.disk).le
  rw [Real.log_div (diam_pos e le_rfl).ne' (e.positive _ (by omega) le_rfl).ne'] at hu
  rw [abs_le] at hh hu ⊢
  constructor <;> linarith [Real.log_nonneg (P.q_one 0)]

def Asymptotic (P : Plane) :=
  Tendsto (fun n => Real.log (diam (levelLocus P.sectors n)) /
    Real.log (chainPeriod P.angle (n+1):ℝ)) atTop (𝓝 (-2))

theorem asymptotic {E : ℕ → ℝ} (h : ∀ i, 4 ≤ P.q i)
    (hg : Tendsto (meanLog P.q) atTop atTop)
    (hs : Tendsto (fun n => E n / mass P.q (n+1)) atTop (𝓝 0))
    (hr : ∀ᶠ n in atTop, ∃ s, Estimates P.sectors n s A.R A.E A.t ∧
      |Real.log (diam (levelLocus P.sectors n) / s (n+1))| ≤ E n) : Asymptotic P := by
  have he : Tendsto (fun n : ℕ => ((n:ℝ)+1)/mass P.q (n+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,meanLog,inv_div] using tendsto_inv_atTop_zero.comp hg
  have hl := (tendsto_const_nhds (x := Real.log 35)).div_atTop (mass_top h)
  have hc := (tendsto_const_nhds (x := Real.log (P.q 0))).div_atTop (mass_top h)
  have ht : Tendsto (fun n : ℕ => (E n + Real.log 35 + 32/A.R * ((n:ℝ)+1) +
      Real.log (P.q 0))/mass P.q (n+1)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero,add_div,mul_div_assoc] using
      ((hs.add hl).add (he.const_mul (32/A.R))).add hc
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [hr] with n hn
  obtain ⟨s,e,hh⟩ := hn
  have hp := mass_pos h n
  rw [Real.norm_eq_abs,period_log,sub_neg_eq_add,
    show Real.log (diam (levelLocus P.sectors n)) / mass P.q (n+1) + 2 =
      (Real.log (diam (levelLocus P.sectors n)) + 2*mass P.q (n+1))/mass P.q (n+1) by
        field_simp,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (error_from_ratio e hh) hp.le

/-- The final denominator is absent from both numerator terms. -/
theorem limit (g : Improved A d Q M L ρ) (hm : 0 < M) (hQ : 4 ≤ Q)
    (u : LeanLibrary.SatelliteShrinking.UnitTail P) (h : ∀ i, Q < P.q i)
    (hg : Tendsto (meanLog P.q) atTop atTop)
    (hs : Tendsto (fun n => (height P.q n + delta P.q L ρ n) / mass P.q (n+1))
      atTop (𝓝 0)) : Asymptotic P := by
  have hq (i) := hQ.trans (h i).le
  apply asymptotic (A := A) (E := fun n => M*reduced P.q L ρ n) hq hg
  · simpa only [reduced,add_div,mul_div_assoc,zero_add,mul_zero] using
      (hs.add (entropy_small hq hg)).const_mul M
  filter_upwards [eventually_gt_atTop d] with n hn
  obtain ⟨s,e,hl,hu⟩ := g (u n) (fun i _ => h i) hn
  exact ⟨s,e,abs_le.mpr ⟨(neg_le_neg (le_mul_of_one_le_right hm.le
    (reduced_one P.q_one L ρ n))).trans hl,hu⟩⟩

end LeanLibrary.LastJumpAccuracy
