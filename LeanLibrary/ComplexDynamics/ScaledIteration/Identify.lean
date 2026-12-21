module

public import LeanLibrary.ComplexDynamics.ScaledIteration.Defs

public section

namespace LeanLibrary.ScaledIteration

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

theorem connected_series {c : ℂ} {g : ℂ → ℂ} (hg : HighSeries c g) (hc : c ∈ mandelbrotSet) :
    ExternalSeries c g := by
  -- BEGIN PROOF
  refine ⟨hg.analytic, hg.normalized, hg.bound, ?_⟩
  intro z hz
  simpa only [scaledRadicand, scaledParameter, radiusStep, (radius_iff c).mpr hc,
    Complex.ofReal_one, one_pow, mul_one, one_mul] using hg.equation z hz
  -- END PROOF

end LeanLibrary.ScaledIteration
