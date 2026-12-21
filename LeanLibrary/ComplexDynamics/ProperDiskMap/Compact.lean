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

theorem constant_compact {U : Set ℂ} {f : ℂ → ℂ} {z : ℂ} (h : ProperToDisk U f) (hz : z ∈ U)
    (hr : ‖f z‖ < 1) (he : ∀ w ∈ connectedComponentIn U z, f w = f z) :
    closure (connectedComponentIn U z) ⊆ U := by
  -- BEGIN PROOF
  have hsub : connectedComponentIn U z ⊆ lowSet U f ‖f z‖ := by
    intro w hw
    exact ⟨connectedComponentIn_subset U z hw, le_of_eq (congrArg norm (he w hw))⟩
  exact (closure_minimal hsub (h.compact _ hr).isClosed).trans fun _ hw => hw.1
  -- END PROOF

end LeanLibrary.ProperDiskMap
