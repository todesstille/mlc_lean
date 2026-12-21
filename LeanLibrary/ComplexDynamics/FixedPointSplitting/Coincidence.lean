module

public import LeanLibrary.ComplexDynamics.FixedPointSplitting.Defs

public section

namespace LeanLibrary.FixedPointSplitting

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse

theorem sigma_zero_iff {h : ℂ → ℂ} {l : ℂ}
    (hb : ‖l-1‖ ≤ 16 * ‖sigma h l‖) (hu : ‖sigma h l‖ ≤ 6 * ‖l-1‖) :
    sigma h l = 0 ↔ l = 1 := by
  -- BEGIN PROOF
  constructor
  · intro hs
    rw [hs, norm_zero, mul_zero] at hb
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))
  · rintro rfl
    simp only [sub_self, norm_zero, mul_zero] at hu
    exact norm_eq_zero.mp (le_antisymm hu (norm_nonneg _))
  -- END PROOF

end LeanLibrary.FixedPointSplitting
