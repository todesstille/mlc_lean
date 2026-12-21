module

public import LeanLibrary.ComplexDynamics.ParameterAnalyticity.Defs

public section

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

theorem roots_uniform (ht : ∀ c ∈ escapingParameters,
      Tendsto (fun p : ℕ × ℂ => orbitRoot p.1 p.2) (around c) (𝓝 (parameterCoord c))) :
    TendstoLocallyUniformlyOn orbitRoot parameterCoord atTop escapingParameters := by
  -- BEGIN PROOF
  apply escaping_open.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro c hc
  have hcoord := (parameter_continuous hc).tendsto.comp (around_projections c).2
  exact (hcoord.prodMk_nhds (ht c hc)).mono_right (nhds_le_uniformity (parameterCoord c))
  -- END PROOF

end LeanLibrary.ParameterAnalyticity
