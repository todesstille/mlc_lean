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

theorem five_distances {x y u v z w : ℂ} {ε : ℝ}
    (hx : dist u x ≤ ε/4) (hu : dist u z ≤ ε/4)
    (hz : dist z w ≤ ε) (hv : dist v w ≤ ε/4) (hy : dist v y ≤ ε/4) :
    dist x y ≤ 2*ε := by
  -- BEGIN PROOF
  rw [dist_comm u x] at hx
  rw [dist_comm v w] at hv
  linarith [dist_triangle x u y, dist_triangle u z y, dist_triangle z w y, dist_triangle w v y]
  -- END PROOF

end LeanLibrary.FirstArcImages
