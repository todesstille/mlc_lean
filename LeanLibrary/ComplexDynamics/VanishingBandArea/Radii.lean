module

public import LeanLibrary.ComplexDynamics.VanishingBandArea.Defs

public section

namespace LeanLibrary.VanishingBandArea

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap
open LeanLibrary.OuterCoordinates
open LeanLibrary.OuterBands
open MeasureTheory
open scoped ENNReal

theorem thin_radius {r : ℝ} (hr : 0 < r) (ht : r < 1) :
    Monotone (thinRadius r) ∧ Tendsto (thinRadius r) atTop (𝓝 1) ∧
    ∀ n : ℕ, r ≤ thinRadius r n ∧ thinRadius r n < 1 := by
  -- BEGIN PROOF
  have hd : 0 < 1 - r := sub_pos.mpr ht
  have hm : Monotone (thinRadius r) := by
    intro i j hij
    change 1 - (1 - r) / ((i : ℝ) + 1) ≤ 1 - (1 - r) / ((j : ℝ) + 1)
    apply sub_le_sub_left
    have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact div_le_div_of_nonneg_left hd.le (by positivity) (add_le_add_left hcast 1)
  have hc : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  refine ⟨hm, ?_, ?_⟩
  · change Tendsto (fun n : ℕ => 1 - (1 - r) / ((n : ℝ) + 1)) atTop (𝓝 1)
    simpa only [sub_zero] using tendsto_const_nhds.sub (hc.const_div_atTop (1 - r))
  · intro n
    have h0 : thinRadius r 0 = r := by simp [thinRadius]
    refine ⟨h0.ge.trans (hm (Nat.zero_le n)), ?_⟩
    exact sub_lt_self _ (div_pos hd (by positivity))
  -- END PROOF

end LeanLibrary.VanishingBandArea
