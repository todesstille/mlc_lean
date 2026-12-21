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

theorem no_closed_component {U : Set ℂ} {f : ℂ → ℂ} {z : ℂ} (h : ProperToDisk U f) (hz : z ∈ U)
    (hr : ‖f z‖ < 1) (he : ∀ w ∈ connectedComponentIn U z, f w = f z)
    (hc : IsClosed (connectedComponentIn U z)) : False := by
  -- BEGIN PROOF
  have hcl : IsClopen (connectedComponentIn U z) := ⟨hc, h.domain.connectedComponentIn⟩
  have hall := hcl.eq_univ ⟨z, mem_connectedComponentIn hz⟩
  have hlow : lowSet U f ‖f z‖ = univ := by
    refine eq_univ_of_forall fun w => ?_
    have hw : w ∈ connectedComponentIn U z := hall.symm ▸ mem_univ w
    exact ⟨connectedComponentIn_subset U z hw, (congrArg norm (he w hw)).le⟩
  have hcompact := h.compact _ hr
  rw [hlow] at hcompact
  exact NormedSpace.unbounded_univ ℂ ℂ hcompact.isBounded
  -- END PROOF

end LeanLibrary.ProperDiskMap
