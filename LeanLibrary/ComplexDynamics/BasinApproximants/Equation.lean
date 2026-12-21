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

theorem high_equation {c z : ℂ} {F G : ℂ → ℂ} (hz : z ≠ 0)
    (he : G z ^ 2 = scaledRadicand c F z) :
    quadraticMap c (highPoint c G z) = highPoint c F (radiusStep c z) := by
  -- BEGIN PROOF
  have hr : (basinRadius c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (basin_range c).1.ne'
  unfold scaledRadicand scaledParameter radiusStep at he
  rw [quadraticMap, highPoint, highPoint, div_pow, he]
  unfold radiusStep
  field_simp [hr, hz]
  ring
  -- END PROOF

end LeanLibrary.BasinApproximants
