module

public import LeanLibrary.ComplexDynamics.ProperInverseDisk.Bijection

/-! ProperInverseDisk — Sheets. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ProperInverseDisk

open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {U V D : Set ℂ} {x y t z : ℂ} {r : ℝ}

theorem sheets (hd : IsOpen D) (hx : x ∈ D)
    (hl : IsLocalHomeomorphOn F (F ⁻¹' D))
    (hb : ∀ t ∈ F ⁻¹' D, BijOn F (connectedComponentIn (F ⁻¹' D) t) D) :
    IsEvenlyCovered F x (F ⁻¹' {x}) := by
  have ho : IsOpen (F ⁻¹' D) := isOpen_iff_mem_nhds.mpr fun _ h =>
    (hl.continuousAt h).preimage_mem_nhds (hd.mem_nhds h)
  rcases (F ⁻¹' D).eq_empty_or_nonempty with h|⟨t,ht⟩
  · exact (IsEvenlyCovered.of_preimage_eq_empty Empty (hd.mem_nhds hx) h).to_isEvenlyCovered_preimage
  let I := (F ⁻¹' {x} : Set ℂ)
  have hi : I ⊆ F ⁻¹' D := preimage_mono (singleton_subset_iff.mpr hx)
  obtain ⟨z,_,hz⟩ := (hb _ ht).surjOn hx
  let : Nonempty I := ⟨⟨z,hz⟩⟩
  let : DiscreteTopology I := isDiscrete_iff_discreteTopology.mp
    (IsDiscrete.of_openPartialHomeomorph F (subset_refl I) (fun _ h => by
      obtain ⟨e,he,he'⟩ := hl _ (hi h); exact ⟨e,he,he'.symm⟩))
  let A (i : I) := connectedComponentIn (F ⁻¹' D) i.val
  have hs (i : I) : i.val ∈ A i := mem_connectedComponentIn (hi i.property)
  have hm (i : I) : BijOn F (A i) D := hb _ (hi i.property)
  have dis : Pairwise (Disjoint on A) := by
    intro i j hn
    apply disjoint_left.mpr
    intro w h₁ h₂
    have hh : A i = A j := (connectedComponentIn_eq h₁).trans (connectedComponentIn_eq h₂).symm
    apply hn
    apply Subtype.ext
    apply (hm i).injOn (hs i) (hh.symm ▸ hs j)
    exact (show F i.val = x from i.property).trans (show F j.val = x from j.property).symm
  have exh : F ⁻¹' D ⊆ ⋃ i, A i := by
    intro u hu
    obtain ⟨w,hw,he⟩ := (hb _ hu).surjOn hx
    apply mem_iUnion.mpr
    refine ⟨⟨w,he⟩,?_⟩
    change u ∈ connectedComponentIn (F ⁻¹' D) w
    rw [← connectedComponentIn_eq hw]; exact mem_connectedComponentIn hu
  let B := IsOpen.trivializationDiscrete A D hd
    (fun i _ h => open_iff ho.connectedComponentIn
      (hl.mono (connectedComponentIn_subset _ _)) (hm i).surjOn h)
    (fun i => (hm i).injOn) (fun i => (hm i).surjOn) dis exh
  exact IsEvenlyCovered.of_trivialization (t := B) hx

end LeanLibrary.ProperInverseDisk
