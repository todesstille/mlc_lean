module

public import LeanLibrary.ComplexDynamics.FirstArcImages.Defs

public section

namespace LeanLibrary.FirstArcImages

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DynamicalRays LeanLibrary.RayTailContraction LeanLibrary.SeparatedLanding
open LeanLibrary.FirstBadScale
open LeanLibrary.UniformRayBand LeanLibrary.ExternalSeries LeanLibrary.ExteriorLogarithm
open LeanLibrary.RayAccumulation

theorem fixed_ratio (k : ℕ) {a : ℝ} (ha : 0 < a) :
    a ≤ 2^k * a ∧ 2^k * a ≤ max 2 (2^k) * a := by
  -- BEGIN PROOF
  have hp : (1 : ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  exact ⟨le_mul_of_one_le_left ha.le hp, mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le⟩
  -- END PROOF

end LeanLibrary.FirstArcImages
