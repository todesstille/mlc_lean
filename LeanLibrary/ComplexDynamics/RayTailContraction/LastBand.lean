module

public import LeanLibrary.ComplexDynamics.RayTailContraction.Defs

public section

namespace LeanLibrary.RayTailContraction

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion
open LeanLibrary.QuadraticSecants
open LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.ExternalLimits LeanLibrary.DynamicalRays
open LeanLibrary.ExteriorCollar
open LeanLibrary.UniformRayBand

theorem tail_last_band {g f V : ℂ → ℂ} {T D ε : ℝ} (h : ExpandingBand g f V T D ε)
    {u : ℂ} (hu : ‖u‖ = 1) {s : ℝ} (hs : 0 < s) (ht : s < T)
    (hl : s/D ≤ s) (he : D*(s/D) = s) :
    dist (dynRay g u (s/D)) (dynRay g u s) ≤ ε/2 := by
  -- BEGIN PROOF
  exact h.band u hu (s / D) s (div_pos hs (zero_lt_one.trans h.scale)) hl ht he.ge
  -- END PROOF

end LeanLibrary.RayTailContraction
