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

theorem uniform_height {g : ℂ → ℂ} {c : ℂ} {ε : ℝ} (h : ExternalSeries c g) (he : 0 < ε)
    (D : ℝ) : ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, 0 < t → t < T → goodBand g univ D (ε/4) t := by
  -- BEGIN PROOF
  exact band_threshold (uniform_band h isOpen_univ (subset_univ _) (by positivity) D)
  -- END PROOF

end LeanLibrary.FirstArcImages
