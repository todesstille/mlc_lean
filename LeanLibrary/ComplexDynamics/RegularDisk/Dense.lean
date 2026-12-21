module

public import LeanLibrary.ComplexDynamics.RegularDisk.Defs

public section

namespace LeanLibrary.RegularDisk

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

theorem regular_dense {U : Set ℂ} {f : ℂ → ℂ} (h : ProperToDisk U f) {V : Set ℂ}
    (ho : IsOpen V) (hs : V ⊆ unitBall) (hv : V.Nonempty) :
    ∃ z ∈ V, z ∈ regularDisk U f := by
  -- BEGIN PROOF
  obtain ⟨z, hn, hz⟩ := ((countable_branch_images h).dense_compl ℝ).exists_mem_open ho hv
  exact ⟨z, hz, hs hz, hn⟩
  -- END PROOF

end LeanLibrary.RegularDisk
