module

public import LeanLibrary.ComplexDynamics.RepellingBarrier.Defs

public section

namespace LeanLibrary.RepellingBarrier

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
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.BottcherUniqueness
open LeanLibrary.ExteriorStability
open LeanLibrary.CanonicalRays
open LeanLibrary.CompactRayArc
open LeanLibrary.RayBarrier

theorem tube_open {K : Set ℂ} {W : Set (ℂ × ℂ)} {c : ℂ}
    (hk : IsCompact K) (ho : IsOpen W) (hs : ∀ z ∈ K, (c,z) ∈ W) :
    ∀ᶠ d in 𝓝 c, ∀ z ∈ K, (d,z) ∈ W := by
  -- BEGIN PROOF
  have hW : W ∈ (𝓝 c) ×ˢ (𝓝ˢ K) := hk.mem_prod_nhdsSet_of_forall (fun z hz ↦ by
    rw [← nhds_prod_eq]
    exact ho.mem_nhds (hs z hz))
  obtain ⟨U, hU, V, hV, hsub⟩ := Filter.mem_prod_iff.mp hW
  have hnear : ∀ᶠ d in 𝓝 c, d ∈ U := hU
  exact hnear.mono (fun d hd z hz ↦ hsub ⟨hd, subset_of_mem_nhdsSet hV hz⟩)
  -- END PROOF

end LeanLibrary.RepellingBarrier
