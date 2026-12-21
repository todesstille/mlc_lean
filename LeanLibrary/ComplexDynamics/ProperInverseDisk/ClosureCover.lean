module

public import LeanLibrary.ComplexDynamics.HornRamification.Result

/-! Invert a locally univalent map on a disk with relatively compact pullback component. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ProperInverseDisk

open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {U V D : Set ℂ} {x y t z : ℂ} {r : ℝ}

theorem local_chart (ha : AnalyticOnNhd ℂ F U) (hd : ∀ x ∈ U, deriv F x ≠ 0) :
    IsLocalHomeomorphOn F U := by
  intro x hx
  have he := (ha x hx).hasStrictDerivAt.hasStrictFDerivAt_equiv (hd x hx)
  exact ⟨he.toOpenPartialHomeomorph F,he.mem_toOpenPartialHomeomorph_source,rfl⟩

theorem interior_projection (ho : IsOpen U) :
    IsLocalHomeomorphOn (Subtype.val : closure U → ℂ) (Subtype.val ⁻¹' U) := by
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
  intro z hz
  let V := (Subtype.val : closure U → ℂ) ⁻¹' U
  refine ⟨V,(ho.preimage continuous_subtype_val).mem_nhds hz,
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal,?_⟩
  have he : range (V.domRestrict (Subtype.val : closure U → ℂ)) = U := by
    ext x
    exact ⟨by rintro ⟨p,rfl⟩; exact p.property,
      fun hx => ⟨⟨⟨x,subset_closure hx⟩,hx⟩,rfl⟩⟩
  rw [he]; exact ho

theorem cover_closure (hu : IsOpen U) (hk : IsCompact (closure U))
    (hf : ContinuousOn F (closure U)) (hd : IsLocalHomeomorphOn F U)
    (hb : closure U ∩ F ⁻¹' D ⊆ U) :
    IsCoveringMapOn ((closure U).domRestrict F) D := by
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.mp hk
  apply IsCoveringMapOn.of_isLocalHomeomorphOn (continuousOn_iff_continuous_domRestrict.mp hf)
  apply (hd.comp (interior_projection hu) (fun _ hx => hx)).mono
  exact fun z hz => hb ⟨z.property,hz⟩

theorem simple {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] {p : X → Y}
    (h : IsCoveringMap p) {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
    {j : T → X} (hc : Continuous j) (hi : Injective j) (a : T) :
    Injective (p ∘ j) ∧ Surjective p := by
  obtain ⟨f,⟨he,hp⟩,_⟩ := h.existsUnique_continuousMap_lifts (ContinuousMap.id Y) (p (j a)) (j a) rfl
  have hh : ∀ w, p (f w) = w := fun w => congrFun hp w
  have hj : f ∘ (p ∘ j) = j := by
    refine h.eq_of_comp_eq (f.continuous.comp (h.continuous.comp hc)) hc ?_ a he
    exact funext fun x => hh _
  refine ⟨fun x y hxy => hi ?_,fun y => ⟨_,hh y⟩⟩
  rw [← hj]
  exact congrArg f hxy

end LeanLibrary.ProperInverseDisk
