module

public import LeanLibrary.ComplexDynamics.ParameterInfinity.Disk
public import LeanLibrary.ComplexDynamics.ParameterInfinity.Open
public import LeanLibrary.ComplexDynamics.ParameterInfinity.Puncture
public import LeanLibrary.ComplexDynamics.ParameterInfinity.Shrink
public import LeanLibrary.ComplexDynamics.ParameterInfinity.Limit
public import LeanLibrary.ComplexDynamics.ParameterInfinity.Proximity
public import LeanLibrary.ComplexDynamics.ParameterInfinity.Slope
public import LeanLibrary.ComplexDynamics.ParameterInfinity.Pullback
public import LeanLibrary.ComplexDynamics.ParameterInfinity.Fill

public section
noncomputable section

namespace LeanLibrary.ParameterInfinity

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

theorem exterior_open : IsOpen exteriorDomain := domain_open infinity_disk

theorem infinity_normalized : HasDerivAt exteriorCoord 1 0 := by
  have he := inversion_near infinity_disk
  exact slope_at_origin he (critical_to_origin (he.mono (fun _ hw => inverted_bound hw)))
    (fun _ hc => normalization_error hc)

theorem exterior_analytic : AnalyticOnNhd ℂ exteriorCoord exteriorDomain := by
  intro w hw
  by_cases hn : w = 0
  · subst w
    apply regular_at_infinity _ infinity_normalized
    filter_upwards [inversion_near infinity_disk, self_mem_nhdsWithin] with z hz hne
    exact regular_at_finite (Or.inr hz) hne
  · exact regular_at_finite hw hn

end LeanLibrary.ParameterInfinity
