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

theorem short_change {g : ℂ → ℂ} {U : Set ℂ} {D ε a b : ℝ} (h : goodBand g U D ε a)
    {w : ℂ} (hw : ‖w‖ = 1) (ha : 0 < a) (hl : a ≤ b) (hu : b ≤ D*a) :
    dist (dynRay g w a) (dynRay g w b) ≤ ε := by
  -- BEGIN PROOF
  exact band_ratio ha hl hu h hw
  -- END PROOF

end LeanLibrary.FirstArcImages
