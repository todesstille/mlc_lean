module

public import LeanLibrary.ComplexDynamics.MandelbrotUniformization.Inversion
public import LeanLibrary.ComplexDynamics.MandelbrotUniformization.Injective
public import LeanLibrary.ComplexDynamics.MandelbrotUniformization.Onto
public import LeanLibrary.ComplexDynamics.MandelbrotUniformization.Derivative
public import LeanLibrary.ComplexDynamics.MandelbrotUniformization.Inverse
public import LeanLibrary.ComplexDynamics.MandelbrotUniformization.Logarithm
public import LeanLibrary.ComplexDynamics.MandelbrotUniformization.Pole

public section
noncomputable section

namespace LeanLibrary.MandelbrotUniformization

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
open LeanLibrary.HighPotential
open LeanLibrary.HighInjectivity
open LeanLibrary.HighUniformization
open LeanLibrary.HighStability
open LeanLibrary.CriticalCoordinate
open LeanLibrary.ParameterContinuity
open LeanLibrary.CriticalProduct
open LeanLibrary.ParameterRoots
open LeanLibrary.ParameterAnalyticity
open LeanLibrary.ParameterInfinity
open LeanLibrary.ExteriorProperness
open LeanLibrary.ProperDiskMap
open LeanLibrary.BranchImages
open LeanLibrary.RegularDisk
open LeanLibrary.ProperFibers
open LeanLibrary.ConstantPortrait
open LeanLibrary.DiskDegreeOne
open LeanLibrary.ExternalCoordinate

variable {z c : ℂ}

theorem parameter_bijection : BijOn parameterCoord escapingParameters puncturedBall :=
  ⟨parameter_maps,parameter_injective,parameter_surjective⟩

theorem mandel_maps : MapsTo mandelPoint puncturedBall escapingParameters :=
  (parameter_inverse parameter_bijection).2

theorem mandel_left (hc : c ∈ escapingParameters) : mandelPoint (parameterCoord c) = c :=
  (parameter_inverse parameter_bijection).1.1 hc

theorem mandel_right (hz : z ∈ puncturedBall) : parameterCoord (mandelPoint z) = z :=
  (parameter_inverse parameter_bijection).1.2 hz

theorem mandel_regular (hz : z ∈ puncturedBall) :
    AnalyticAt ℂ mandelPoint z ∧ deriv mandelPoint z ≠ 0 := by
  have hc := mandel_maps hz
  have h := inverse_regular_at escaping_open hc (parameter_analytic _ hc)
    (parameter_regular parameter_injective hc) (parameter_inverse parameter_bijection).1.1
  rwa [mandel_right hz] at h

theorem mandel_height (hz : z ∈ puncturedBall) :
    parameterHeight (mandelPoint z) = -Real.log ‖z‖ :=
  coordinate_height (mandel_maps hz) (mandel_right hz)

theorem mandel_normalized (hz : z ∈ puncturedBall) :
    mandelPoint z * z = basinSeries (mandelPoint z) (criticalCoord (mandelPoint z)) :=
  outside_pole hz (mandel_right hz) (mandel_maps hz)

end LeanLibrary.MandelbrotUniformization
