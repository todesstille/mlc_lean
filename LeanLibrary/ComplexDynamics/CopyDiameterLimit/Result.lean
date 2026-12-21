module

public import LeanLibrary.ComplexDynamics.CopyDiameterLimit.Small

/-! CopyDiameterLimit — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CopyDiameterLimit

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

open LeanLibrary.PhysicalCriterion

open LeanLibrary.TransferLoss

variable {T κ K : ℝ} {q : ℕ → ℝ} {v y : ℕ → ℕ → ℝ} {l m N : ℕ}

open LeanLibrary.TruncatedMarks

variable {u : ℕ} {α : ℝ}

open LeanLibrary.LevelDebits

variable {f : ℕ → ℝ} {D c ρ L : ℝ} {F : Finset ℕ}

open LeanLibrary.DropPredecessors

open scoped Classical

open LeanLibrary.DropCover

open LeanLibrary.DropMass

variable {s : ℕ → ℝ} {a : ℝ}

open LeanLibrary.CopyLogScale

open LeanLibrary.LastBlockJump

open LeanLibrary.UniformCopyRate

open LeanLibrary.RelativeAccuracy

variable {M : ℝ}

theorem combined (hq : ∀ i, 4 ≤ q i) (hg : Tendsto (meanLog q) atTop atTop)
    (h : LocalSmall q L ρ) (M a b c : ℝ) :
    Tendsto (fun n => (M*remainder q L ρ n + a + b*((n:ℝ)+1) + c)/mass q (n+1))
      atTop (𝓝 0) := by
  have he := (remainder_small hq hg h).const_mul M
  have ha := (tendsto_const_nhds (x := a)).div_atTop (mass_top hq)
  have hc := (tendsto_const_nhds (x := c)).div_atTop (mass_top hq)
  have hb : Tendsto (fun n : ℕ => ((n:ℝ)+1) / mass q (n+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,meanLog,inv_div] using tendsto_inv_atTop_zero.comp hg
  simpa only [mul_zero,add_zero,add_div,mul_div_assoc] using
    ((he.add ha).add (hb.const_mul b)).add hc

/-- The limit uses the period and diameter of each actual copy. The
auxiliary scale sequence is allowed to be chosen anew for every cutoff. -/
theorem limit (g : Accuracy A d Q M L ρ) (hm : 0 < M) (hQ : 4 ≤ Q)
    (u : LeanLibrary.SatelliteShrinking.UnitTail P) (h : ∀ i, Q < P.q i)
    (hg : Tendsto (meanLog P.q) atTop atTop) (hs : LocalSmall P.q L ρ) :
    Tendsto (fun n => Real.log (diam (levelLocus P.sectors n)) /
      Real.log (chainPeriod P.angle (n+1):ℝ)) atTop (𝓝 (-2)) := by
  have hq (i) := hQ.trans (h i).le
  have he := combined hq hg hs M (Real.log 35) (32/A.R) (Real.log (P.q 0))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [eventually_gt_atTop d] with n hn
  have hp := mass_pos hq n
  have hh := g.error hm (u n) (fun i _ => h i) hn
  rw [Real.norm_eq_abs,period_log,sub_neg_eq_add,
    show Real.log (diam (levelLocus P.sectors n)) / mass P.q (n+1) + 2 =
      (Real.log (diam (levelLocus P.sectors n)) + 2*mass P.q (n+1))/mass P.q (n+1) by
        field_simp,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right hh hp.le

end LeanLibrary.CopyDiameterLimit
