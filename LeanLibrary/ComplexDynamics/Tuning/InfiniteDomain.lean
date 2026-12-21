module

public import LeanLibrary.ComplexDynamics.Tuning.BoundaryDomain

/-! The simultaneous uniqueness domain beyond the individual components. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.ParabolicRoots LeanLibrary.FiniteExceptions
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.MilnorUniformization
open CriticalRay
namespace Root

variable {P Q : Root} {x y z : ℂ} {n : ℕ} {S : Set ℂ}

/-- Move to a contact and then to a contact of its satellite. The latter
cannot also belong to the initial component closure, since it would have
two distinct formal parabolic periods. -/
theorem avoid_component {D : Set ℂ} (hD : IsComponent n D) :
    frontier mandelbrotSet ⊆ closure (frontier mandelbrotSet ∩ (closure D)ᶜ) := by
  intro y hy
  by_cases hh : y ∈ closure D
  · have hy' := on_edge hD hy hh
    rw [← dense_contacts hD] at hy'
    refine closure_minimal ?_ isClosed_closure hy'
    intro a ha
    have hm := (contacts_boundary hD ha).2
    obtain ⟨_,k,hk,K,hK,ha'⟩ := ha
    have ha := on_edge hK hm ha'
    rw [← dense_contacts hK] at ha
    refine closure_mono ?_ ha
    intro b hb
    refine ⟨(contacts_boundary hK hb).2,fun he => ?_⟩
    obtain ⟨hb',j,hj,J,hJ,hb''⟩ := hb
    exact hj.ne (order_unique (contact_order hD hK hk ⟨he,hb'⟩)
      (contact_order hK hJ hj ⟨hb',hb''⟩))
  exact subset_closure ⟨hy,hh⟩

theorem avoid_point (z : ℂ) :
    frontier mandelbrotSet ⊆ closure (frontier mandelbrotSet ∩ ({z} : Set ℂ)ᶜ) := by
  by_cases hz : z ∈ componentUnion
  · obtain ⟨_,D,hD,hz⟩ := hz
    exact (avoid_component hD).trans (closure_mono (inter_subset_inter_right _
      (compl_subset_compl.mpr (singleton_subset_iff.mpr hz))))
  rw [← closure_roots]
  apply closure_mono
  rintro _ ⟨P,rfl⟩
  exact ⟨subset_closure ⟨P,rfl⟩,fun h => hz ((show P.point = z from h) ▸ P.point_mem)⟩

theorem finite_countable : {d | PostcriticallyFinite d}.Countable := by
  have hc : (⋃ i : ℕ, ⋃ j : ℕ,
      {c : ℂ | (quadraticMap c)^[i] c = (quadraticMap c)^[i+(j+1)] c}).Countable :=
    countable_iUnion fun i => countable_iUnion fun j =>
      (critical_finite (show i < i+(j+1) by omega)).countable
  refine hc.mono ?_
  intro d hd
  obtain ⟨i,p,hp,hx⟩ := finite_relation hd
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,by
    rw [mem_ofPred_eq,add_comm i (j+1),iterate_add_apply,hx.eq]⟩⟩

private def Large (S : Set ℂ) : Prop :=
  IsGδ S ∧ Dense ((Subtype.val : frontier mandelbrotSet → ℂ) ⁻¹' S)

private theorem large_iff : Large S ↔
    IsGδ S ∧ frontier mandelbrotSet ⊆ closure (frontier mandelbrotSet ∩ S) := by
  unfold Large Dense
  simp only [IsInducing.subtypeVal.closure_eq_preimage_closure_image, image_preimage_eq_inter_range,
    Subtype.range_coe,inter_comm S,mem_preimage]
  exact and_congr_right fun _ => ⟨fun h x hx => h ⟨x,hx⟩,fun h x => h x.property⟩

private theorem large_inter {T : Set ℂ} (hs : Large S) (ht : Large T) : Large (S ∩ T) := by
  let : IsClosed (frontier mandelbrotSet) := isClosed_frontier
  let : CompleteSpace (frontier mandelbrotSet) := IsClosed.completeSpace_coe
  exact ⟨hs.1.inter ht.1,Dense.inter_of_Gδ (hs.1.preimage continuous_subtype_val)
    (ht.1.preimage continuous_subtype_val) hs.2 ht.2⟩

private theorem large_iInter {ι : Type} [Countable ι] {F : ι → Set ℂ}
    (h : ∀ i, Large (F i)) : Large (⋂ i, F i) := by
  let : IsClosed (frontier mandelbrotSet) := isClosed_frontier
  let : CompleteSpace (frontier mandelbrotSet) := IsClosed.completeSpace_coe
  refine ⟨IsGδ.iInter (fun i => (h i).1),?_⟩
  rw [preimage_iInter]
  exact dense_iInter_of_Gδ (fun i => (h i).1.preimage continuous_subtype_val)
    (fun i => (h i).2)

private theorem large_components_compl : Large componentUnionᶜ := by
  let C := ⋃ k : ℕ, {D | IsComponent k D}
  have : Countable C := (countable_iUnion fun k => (finite_components k).countable).to_subtype
  have he : componentUnionᶜ = ⋂ D : C, (closure (D : Set ℂ))ᶜ := by
    ext x
    simp only [mem_iInter,mem_compl_iff]
    exact ⟨fun h D hx => by
      obtain ⟨n,hn⟩ := mem_iUnion.mp D.property
      exact h ⟨n,_,hn,hx⟩,fun h ⟨k,D,hD,hx⟩ => h ⟨D,mem_iUnion.mpr ⟨k,hD⟩⟩ hx⟩
  rw [he]
  apply large_iInter
  intro D
  obtain ⟨k,hD⟩ := mem_iUnion.mp D.property
  exact large_iff.mpr ⟨isClosed_closure.isOpen_compl.isGδ,avoid_component (n := k) hD⟩

private theorem large_countable_compl (hs : S.Countable) : Large Sᶜ := by
  have : Countable S := hs.to_subtype
  have he : Sᶜ = ⋂ z : S, ({(z:ℂ)} : Set ℂ)ᶜ := by
    ext x
    simp only [mem_iInter,mem_compl_iff,mem_singleton_iff]
    exact ⟨fun h z he => h (he.symm ▸ z.property),fun h hx => h ⟨x,hx⟩ rfl⟩
  rw [he]
  exact large_iInter fun z => large_iff.mpr
    ⟨isClosed_singleton.isOpen_compl.isGδ,avoid_point z⟩

/-- Deleting all component closures and any additional countable set
still leaves a dense Gδ of boundary parameters with unique iterated lifts. -/
theorem beyond_components (hs : S.Countable) :
    let E := boundaryDomain ∩ componentUnionᶜ ∩ Sᶜ
    IsGδ E ∧ closure E = frontier mandelbrotSet := by
  have hb : Large boundaryDomain := large_iff.mpr ⟨boundary_gdelta,by
    rw [inter_eq_self_of_subset_right (show boundaryDomain ⊆ frontier mandelbrotSet from
      inter_subset_left),boundary_dense]⟩
  have hh := large_iff.mp (large_inter (large_inter hb large_components_compl)
    (large_countable_compl hs))
  exact ⟨hh.1,subset_antisymm (closure_minimal (fun _ h => h.1.1.1) isClosed_frontier)
    (hh.2.trans (closure_mono inter_subset_right))⟩

theorem infinite_targets :
    let E := {d | d ∈ boundaryDomain ∧ d ∉ componentUnion ∧ ¬ PostcriticallyFinite d}
    IsGδ E ∧ closure E = frontier mandelbrotSet := by
  have h := beyond_components finite_countable
  dsimp only at h
  rw [inter_assoc] at h
  exact h

end Root

end LeanLibrary.Tuning
