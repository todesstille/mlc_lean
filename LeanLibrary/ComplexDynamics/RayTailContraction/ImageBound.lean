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

theorem image_bound {g f V : ℂ → ℂ} {T D ε : ℝ} {n : ℕ} (h : ExpandingBand g f V T D ε)
    (ih : tailBound g T D ε n) {u : ℂ} (hu : ‖u‖ = 1)
    {t s : ℝ} (ht : 0 < t) (hs : s < T) (hl : D*t < s)
    (hi : s ≤ D^n*(D*t)) (he : D*(s/D) = s) :
    dist (f (dynRay g u t)) (f (dynRay g u (s/D))) ≤ ε := by
  -- BEGIN PROOF
  have hD : 0 < D := zero_lt_one.trans h.scale
  have hDt := mul_pos hD ht
  have hs' : 0 < s / D := div_pos (hDt.trans hl) hD
  rw [h.iterate u hu t ht, h.iterate u hu (s / D) hs', he]
  exact ih (V u) (h.unit u hu) (D * t) s hDt hl.le hs hi
  -- END PROOF

end LeanLibrary.RayTailContraction
