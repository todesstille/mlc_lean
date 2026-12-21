module

public import LeanLibrary.ComplexDynamics.HighPotential.Defs

public section

namespace LeanLibrary.HighPotential

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability
open LeanLibrary.HighSeriesLimit
open LeanLibrary.ScaledIteration

theorem error_expansion {c z : ℂ} {g : ℂ → ℂ} (h : HighSeries c g) (hz : z ∈ puncturedBall) (n : ℕ) :
    |potential c (highPoint c g (highIter c n z)) - targetHeight c (highIter c n z)| =
      (2:ℝ)^n * |potential c (highPoint c g z) - targetHeight c z| := by
  -- BEGIN PROOF
  rw [← high_iterate h hz n, quadratic_height, iterated_target (step_domain c hz),
    ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^n)]
  -- END PROOF

end LeanLibrary.HighPotential
