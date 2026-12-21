module

public import LeanLibrary.ComplexDynamics.ParameterContinuity.Defs

public section

namespace LeanLibrary.ParameterContinuity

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

theorem critical_limit_norm {b : ℕ → ℂ} {c z : ℂ} (hb : Tendsto b atTop (𝓝 c))
    (he : ∀ᶠ n in atTop, b n ∈ escapingParameters)
    (hz : Tendsto (fun n => criticalCoord (b n)) atTop (𝓝 z)) :
    ‖z‖ = basinRadius c := by
  -- BEGIN PROOF
  exact tendsto_nhds_unique_of_eventuallyEq hz.norm
    ((continuous_basin_radius.tendsto c).comp hb) (he.mono fun _ hn => critical_radius hn)
  -- END PROOF

end LeanLibrary.ParameterContinuity
