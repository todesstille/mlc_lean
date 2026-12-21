module

public import LeanLibrary.ComplexDynamics.CriticalCoordinate.Open
public import LeanLibrary.ComplexDynamics.CriticalCoordinate.Value
public import LeanLibrary.ComplexDynamics.CriticalCoordinate.Inverse
public import LeanLibrary.ComplexDynamics.CriticalCoordinate.Radius
public import LeanLibrary.ComplexDynamics.CriticalCoordinate.Scale
public import LeanLibrary.ComplexDynamics.CriticalCoordinate.Image
public import LeanLibrary.ComplexDynamics.CriticalCoordinate.Origin
public import LeanLibrary.ComplexDynamics.CriticalCoordinate.Unique

public section
noncomputable section

namespace LeanLibrary.CriticalCoordinate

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

variable {c : ℂ}

theorem critical_data (hc : c ∈ escapingParameters) :
    criticalCoord c ∈ puncturedBall ∧ highPoint c (basinSeries c) (criticalCoord c) = c :=
  critical_inverse (critical_above hc)

theorem critical_radius (hc : c ∈ escapingParameters) : ‖criticalCoord c‖ = basinRadius c :=
  critical_norm (critical_data hc).1 (critical_data hc).2

theorem parameter_modulus (hc : c ∈ escapingParameters) :
    ‖parameterCoord c‖ = Real.exp (-parameterHeight c) :=
  (parameter_norm (critical_radius hc)).trans (critical_height c).2

theorem parameter_maps : MapsTo parameterCoord escapingParameters puncturedBall :=
  fun _ hc => parameter_range hc (parameter_norm (critical_radius hc))

theorem parameter_normalization (hc : c ∈ escapingParameters) :
    c * parameterCoord c = basinSeries c (criticalCoord c) :=
  parameter_product (critical_data hc).1 (critical_data hc).2

end LeanLibrary.CriticalCoordinate
