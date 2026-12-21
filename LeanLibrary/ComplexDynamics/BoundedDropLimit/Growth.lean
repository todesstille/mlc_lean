module

public import LeanLibrary.ComplexDynamics.BoundedDropAccuracy.Result

/-! Part II Appendix A. Bounded drops, divergent denominators and asymptotic accuracy. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BoundedDropLimit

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

open LeanLibrary.LastJumpAccuracy

open LeanLibrary.DropMass
variable {f : ℕ → ℝ} {u : ℕ}

open LeanLibrary.BoundedDropMass

open LeanLibrary.BoundedDropAccuracy

open LeanLibrary.SatelliteShrinking

theorem mean_grows (hg : Grows P) : Tendsto (meanLog P.q) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  obtain ⟨k,hk⟩ := eventually_atTop.1
    ((Real.tendsto_log_atTop.comp hg).eventually (eventually_ge_atTop (2*|b|)))
  filter_upwards [eventually_ge_atTop (2*k)] with n hn
  have he := Finset.sum_le_sum (s := Finset.Ico k (n+1)) (fun j hj =>
    hk j (Finset.mem_Ico.mp hj).1)
  simp only [Function.comp_def,Finset.sum_const,nsmul_eq_mul,Finset.card_range,Nat.cast_add,Nat.cast_one,
    Finset.sum_Ico_eq_sub _ (show k ≤ n+1 by omega)] at he
  change _ ≤ mass P.q (n+1) - mass P.q k at he
  rw [meanLog,le_div_iff₀ (by positivity)]
  have hh : 2*(k:ℝ) ≤ n := by exact_mod_cast hn
  apply (mul_le_mul_of_nonneg_right (le_abs_self b)
    (by positivity : 0 ≤ (n:ℝ)+1)).trans
  nlinarith [mass_nonneg P.q_one k,abs_nonneg b]

theorem fixed_cost_small (h : ∀ i, 4 ≤ P.q i) (hg : Grows P) (c G : ℝ) :
    Tendsto (fun n : ℕ => (c*((n:ℝ)+1)+G)/mass P.q (n+1)) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => ((n:ℝ)+1)/mass P.q (n+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,meanLog,inv_div] using tendsto_inv_atTop_zero.comp (mean_grows hg)
  simpa only [add_div,mul_div_assoc,mul_zero,zero_add] using
    (he.const_mul c).add ((tendsto_const_nhds (x := G)).div_atTop (mass_top h))

theorem final_window (hg : Grows P) (m : ℕ) (Z : ℝ) :
    ∀ᶠ n in atTop, m ≤ n ∧ High Z (P.drop (n-m)).angle m := by
  obtain ⟨l,hl⟩ := eventually_atTop.1 (hg.eventually (eventually_gt_atTop Z))
  filter_upwards [eventually_ge_atTop (l+m)] with n hn
  refine ⟨by omega,?_⟩
  intro i _
  rw [P.angle_drop]
  exact hl _ (by omega)

end LeanLibrary.BoundedDropLimit
