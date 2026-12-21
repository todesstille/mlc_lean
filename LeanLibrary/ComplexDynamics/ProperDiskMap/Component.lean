module

public import LeanLibrary.ComplexDynamics.ProperDiskMap.Defs

public section

namespace LeanLibrary.ProperDiskMap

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

theorem component_constant {U : Set ℂ} {f : ℂ → ℂ} {z : ℂ} (h : ProperToDisk U f) (hz : z ∈ U)
    (he : ∀ᶠ w in 𝓝 z, f w = f z) :
    ∀ w ∈ connectedComponentIn U z, f w = f z := by
  -- BEGIN PROOF
  have hf := h.analytic.mono (connectedComponentIn_subset U z)
  have hg : AnalyticOnNhd ℂ (fun _ : ℂ => f z) (connectedComponentIn U z) :=
    analyticOnNhd_const
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_connectedComponentIn
    (mem_connectedComponentIn hz) he
  -- END PROOF

end LeanLibrary.ProperDiskMap
