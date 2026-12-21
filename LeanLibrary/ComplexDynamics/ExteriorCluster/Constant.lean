module

public import LeanLibrary.ComplexDynamics.ExteriorCluster.Defs

public section

namespace LeanLibrary.ExteriorCluster

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling

theorem constant_on_boundary {f : ℂ → ℂ} {S : Set ℂ} (ha : AnalyticOnNhd ℂ f rightPlane)
    (ho : IsOpen rightPlane) (hc : IsPreconnected rightPlane) (h1 : (1 : ℂ) ∈ rightPlane)
    (hm : MapsTo f rightPlane S) (hi : interior S = ∅) :
    ∀ w ∈ rightPlane, f w = f 1 := by
  -- BEGIN PROOF
  rcases ha.is_constant_or_isOpen hc with ⟨b, hb⟩ | hOpen
  · exact fun w hw ↦ (hb w hw).trans (hb 1 h1).symm
  · have hs : f '' rightPlane ⊆ interior S :=
      (hOpen _ subset_rfl ho).subset_interior_iff.mpr hm.image_subset
    have hmem := hs (mem_image_of_mem f h1)
    rw [hi] at hmem
    exact hmem.elim
  -- END PROOF

end LeanLibrary.ExteriorCluster
