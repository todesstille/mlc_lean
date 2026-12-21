module

public import LeanLibrary.ComplexDynamics.Schleicher.Impressions

/-! Consequences when all parameter fibers are trivial. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.CompactSides LeanLibrary.FiniteFrontierTests LeanLibrary.ParameterRayCuts
open LeanLibrary.MandelbrotConnected LeanLibrary.Tuning

variable {x y z u v r s : ℂ} {B U M : Set ℂ}
open LeanLibrary.MandelbrotUniformization LeanLibrary.ParameterHeight LeanLibrary.ParameterLevels
open LeanLibrary.ParameterContinuity LeanLibrary.ExternalUniformization LeanLibrary.DiskRadical
open LeanLibrary.GreenContinuity LeanLibrary.ExternalCoordinate LeanLibrary.ExternalEscape

/-- Recover the topological space property from relative connected
neighborhoods in the ambient space. -/
theorem local_space (h : ∀ x ∈ M, ConnectedAtPoint M x) : LocallyConnectedSpace M := by
  refine locallyConnectedSpace_iff_connected_subsets.mpr fun x U hu => ?_
  have hi : Subtype.val '' U ∈ 𝓝[M] (x:ℂ) := by
    rw [← map_nhds_subtype_val x,mem_map,preimage_image_eq _ Subtype.val_injective]
    exact hu
  obtain ⟨V,hv,hv',hc⟩ := (h x x.property).2 _ hi
  rw [← map_nhds_subtype_val x,mem_map] at hv
  refine ⟨_,hv,IsEmbedding.subtypeVal.isInducing.isPreconnected_image.mp ?_,?_⟩
  · rw [Subtype.image_preimage_val,inter_eq_self_of_subset_right (hv'.trans inter_subset_left)]
    exact hc.isPreconnected
  · exact (preimage_mono (hv'.trans inter_subset_right)).trans
      (preimage_image_eq _ Subtype.val_injective).subset

theorem impression_frontier (hu : ‖u‖ = 1) (hy : y ∈ impression u) :
    y ∈ frontier mandelbrotSet := by
  rw [frontier_eq_closure_inter_closure]
  exact ⟨subset_closure (impression_member hu hy),
    ClusterPt.mem_closure_of_mem hy _ (mem_map.mpr
      (mem_of_superset self_mem_nhdsWithin mandel_maps))⟩

/-- Only boundary fibers are needed. This is a conditional implication,
with no hypothesis of local connectivity on the interior boundary. -/
theorem global_of_trivial (h : ∀ x ∈ frontier mandelbrotSet, fiber x ⊆ {x}) :
    LocallyConnectedSpace mandelbrotSet ∧ LocallyConnectedSpace (frontier mandelbrotSet) ∧
    ∃ L : ℂ → ℂ, ContinuousOn L {u | ‖u‖ = 1} ∧
      ∀ u, ‖u‖ = 1 → L u ∈ frontier mandelbrotSet ∧ ParameterLands u (L u) ∧
        impression u = {L u} ∧ Tendsto mandelPoint (𝓝[puncturedBall] u) (𝓝 (L u)) := by
  have hb (x : ℂ) (hx : x ∈ frontier mandelbrotSet) := frontier_local hx (h x hx)
  refine ⟨local_space ?_,local_space hb,?_⟩
  · intro x hx
    by_cases hi : x ∈ interior mandelbrotSet
    · refine ⟨hx,fun U hu => ?_⟩
      have hh := mem_interior_iff_mem_nhds.mp hi
      rw [nhdsWithin_eq_nhds.mpr hh] at hu
      obtain ⟨r,hr,hb'⟩ := Metric.mem_nhds_iff.mp (inter_mem hh hu)
      exact ⟨_,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr),hb',
        ⟨⟨_,mem_ball_self hr⟩,isPreconnected_ball⟩⟩
    exact local_at_trivial_fiber hx (h x ⟨subset_closure hx,hi⟩)
  · have hs (u : ℂ) (hu : ‖u‖ = 1) : ∃ x, impression u = {x} := by
      obtain ⟨x,hx,he⟩ := one_fiber hu
      exact ⟨x,Subset.antisymm (he.trans (h _ (impression_frontier hu hx)))
        (singleton_subset_iff.mpr hx)⟩
    choose! L he using hs
    have hm (u : ℂ) (hu : ‖u‖ = 1) : L u ∈ impression u :=
      singleton_subset_iff.mp (he u hu).symm.subset
    refine ⟨L,?_,fun u hu => ?_⟩
    · intro u hu
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [eventually_mem_nhdsWithin,
        (nearby_impressions hu (he u hu).subset hε).filter_mono nhdsWithin_le_nhds]
          with v hv hnear
      exact hnear (hm v hv)
    · have ht := exterior_limit hu (he u hu).subset
      exact ⟨impression_frontier hu (hm u hu),ht.comp (radial_within hu),he u hu,ht⟩

end LeanLibrary.Schleicher
