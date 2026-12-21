module

public import LeanLibrary.ComplexDynamics.ParameterAnalyticity.Exponent
public import LeanLibrary.ComplexDynamics.ParameterAnalyticity.Limit
public import LeanLibrary.ComplexDynamics.ParameterAnalyticity.Uniform
public import LeanLibrary.ComplexDynamics.ParameterAnalyticity.Rectangle
public import LeanLibrary.ComplexDynamics.ParameterAnalyticity.Shrink
public import LeanLibrary.ComplexDynamics.ParameterAnalyticity.Weierstrass

public section
noncomputable section

namespace LeanLibrary.ParameterAnalyticity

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

theorem local_root_limit :
    TendstoLocallyUniformlyOn orbitRoot parameterCoord atTop escapingParameters :=
  roots_uniform (fun _ hc => roots_converge hc (root_exponent (product_limit hc)))

theorem parameter_analytic : AnalyticOnNhd ℂ parameterCoord escapingParameters := by
  intro c hc
  obtain ⟨V,hv,hs⟩ := eventual_slit (product_limit hc)
  obtain ⟨U,ho,hm,hu,he⟩ := root_patch hc hv hs
  exact root_limit_analytic ho hu he local_root_limit c hm

end LeanLibrary.ParameterAnalyticity
