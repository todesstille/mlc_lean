module

public import LeanLibrary.ComplexDynamics.LimbParameterTransfer.Result

/-! The finite diameter input for the full copy and arbitrary signed lists. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FiniteLimbScale

open Complex Function Set Filter Metric Topology

open LeanLibrary.SatelliteTower LeanLibrary.RationalSatelliteChains LeanLibrary.SatelliteNesting
open LeanLibrary.TowerCriticalVisits LeanLibrary.FixedDepth LeanLibrary.HighTypeLimb
open LeanLibrary.LimbParameterTransfer LeanLibrary.BlockFraction LeanLibrary.RotationSheets
open LeanLibrary.RotationTree LeanLibrary.RationalAttachments
variable {n M : ℕ} {m : ℤ} {L : List ℤ}
variable {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.SatelliteSector

/-- The extra factor is independent of every digit after the first. -/
theorem leading_digit (hw : Valid (m :: L)) :
    ‖(ratio (m :: L) : ℂ)‖ ≤ 2 / |(m:ℝ)| := by
  obtain ⟨hm,hL⟩ := valid_cons.mp hw
  have hh := center_inside hL
  rw [mem_ball,dist_zero_right] at hh
  have he := norm_sub_norm_le (m:ℂ) (ratio L:ℂ)
  rw [Complex.norm_intCast] at he
  have hp : 0 < |(m:ℝ)| := by linarith
  have hq : 0 < ‖(m:ℂ) - (ratio L:ℂ)‖ := by linarith
  rw [ratio,Rat.cast_inv,Rat.cast_sub,Rat.cast_intCast,norm_inv,← one_div]
  exact (div_le_div_iff₀ hq hp).mpr (by linarith)

/-- Only upper bounds are needed, on the given finite prefix. -/
def RotationUpper (n M : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 1 < C ∧
    ∀ {ang mH roots}, Prefix ang mH roots (n+1) →
    (∀ i ≤ n, Short M (ang i)) → (∀ i ≤ n, 0 < i → |(ang i : ℝ)| < ε) →
    UpperAt ang roots n C

theorem upper (h : Estimate (n+1) M) : RotationUpper n M := by
  obtain ⟨ε,hε,C,hC,h⟩ := h
  refine ⟨ε,hε,C,hC,?_⟩
  intro ang mH roots hp hs ha y hy V hV
  rw [← den_product ang]
  exact (((h rfl hp hs ha y hy).2 V hV).2).le

theorem capture {j : ℕ} (h : FromMain ang (mH,roots))
    (E : (i : ℕ) → LevelSector (chainPeriod ang) mH ang roots i) (hj : n ≤ j) :
    levelLocus E j ⊆ sectorBody E n := by
  intro x hx
  apply (return_locus_compact (E n).data.wake).2.1
  rcases hj.eq_or_lt with rfl|hlt
  · exact hx
  exact (earlier_level h.2 hx hlt).1

end LeanLibrary.FiniteLimbScale
