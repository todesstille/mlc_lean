module

public import LeanLibrary.ComplexDynamics.ExteriorProperness.Norm
public import LeanLibrary.ComplexDynamics.ExteriorProperness.Zero
public import LeanLibrary.ComplexDynamics.ExteriorProperness.Inside
public import LeanLibrary.ComplexDynamics.ExteriorProperness.Outside
public import LeanLibrary.ComplexDynamics.ExteriorProperness.Continuous
public import LeanLibrary.ComplexDynamics.ExteriorProperness.Bound
public import LeanLibrary.ComplexDynamics.ExteriorProperness.Subset
public import LeanLibrary.ComplexDynamics.ExteriorProperness.Proper

public section
noncomputable section

namespace LeanLibrary.ExteriorProperness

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

theorem extended_continuous : Continuous extendedRadius :=
  radius_continuous (fun _ hw => exterior_modulus hw)

theorem compact_in_domain {r : ℝ} (hr : r < 1) :
    innerCompact r ⊆ exteriorDomain :=
  compact_subset hr (fun _ hw => constant_outside hw)

theorem compact_sublevel {r : ℝ} (hr : r < 1) :
    IsCompact (innerCompact r) :=
  compact_radius extended_continuous domain_bounded (compact_in_domain hr)

end LeanLibrary.ExteriorProperness
