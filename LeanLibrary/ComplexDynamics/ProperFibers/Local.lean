module

public import LeanLibrary.ComplexDynamics.ProperFibers.Defs

public section

namespace LeanLibrary.ProperFibers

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
open LeanLibrary.RegularDisk

theorem regular_sheet {U : Set ℂ} {f : ℂ → ℂ} {x : ℂ} (h : ProperToDisk U f)
    (hx : x ∈ U) (hr : f x ∈ regularDisk U f) :
    ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ InjOn f V := by
  -- BEGIN PROOF
  obtain ⟨W, hW, hi⟩ :=
    (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (h.analytic x hx)).mpr (regular_preimage hx hr)
  refine ⟨interior W ∩ U, isOpen_interior.inter h.domain,
    ⟨mem_interior_iff_mem_nhds.mpr hW, hx⟩, inter_subset_right, ?_⟩
  exact hi.mono (inter_subset_left.trans interior_subset)
  -- END PROOF

end LeanLibrary.ProperFibers
