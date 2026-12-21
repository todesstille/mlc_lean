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

theorem arc_formula {g : ℂ → ℂ} {c u : ℂ} {t s ε : ℝ} {k : ℕ} (h : ExternalSeries c g)
    (hu : ‖u‖ = 1) (ht : 0 < t)
    (he : ∀ w : ℂ, ‖w‖ = 1 → ∀ a ∈ Icc t s, ∀ b ∈ Icc t s,
      dist (dynRay g w (2^k*a)) (dynRay g w (2^k*b)) ≤ 2*ε) :
    smallImages c (rayArc g u t s) k ε := by
  -- BEGIN PROOF
  rintro z ⟨a, ha, rfl⟩ w ⟨b, hb, rfl⟩
  rw [ray_iterate h hu (ht.trans_le ha.1), ray_iterate h hu (ht.trans_le hb.1)]
  exact he _ (power_direction_norm hu k) a ha b hb
  -- END PROOF

end LeanLibrary.FirstArcImages
