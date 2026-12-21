module

public import LeanLibrary.ComplexDynamics.BasinApproximants.Defs

public section

namespace LeanLibrary.BasinApproximants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk

theorem next_high_height {c z : ℂ} {F G : ℂ → ℂ} (h : HighApprox c F) (hz : z ∈ puncturedBall)
    (he : quadraticMap c (highPoint c G z) = highPoint c F (radiusStep c z)) :
    targetHeight c z ≤ potential c (highPoint c G z) := by
  -- BEGIN PROOF
  have hn : z ≠ 0 := Set.mem_singleton_iff.not.mp hz.2
  have hh := h.height _ (scaled_punctured c hz)
  have hc : potential c (quadraticMap c (highPoint c G z)) = 2 * potential c (highPoint c G z) := by
    simpa only [Function.iterate_one, pow_one] using quadratic_height c (highPoint c G z) 1
  rw [height_double hn (step_norm c z), ← he, hc] at hh
  linarith
  -- END PROOF

end LeanLibrary.BasinApproximants
