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

theorem clip_change {g : ℂ → ℂ} {D ε a s : ℝ} (h : goodBand g univ D (ε/4) a)
    (hd : 2 ≤ D) {w : ℂ} (hw : ‖w‖ = 1) (ha : 0 < a) (hs : a ≤ s) :
    dist (dynRay g w a) (dynRay g w (min (2*a) s)) ≤ ε/4 := by
  -- BEGIN PROOF
  obtain ⟨hl, hh⟩ := clip_ratio ha hs
  exact band_ratio ha hl (hh.trans (mul_le_mul_of_nonneg_right hd ha.le)) h hw
  -- END PROOF

end LeanLibrary.FirstArcImages
