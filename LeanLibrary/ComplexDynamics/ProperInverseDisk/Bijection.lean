module

public import LeanLibrary.ComplexDynamics.ProperInverseDisk.ClosureCover

/-! ProperInverseDisk — Bijection. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ProperInverseDisk

open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {U V D : Set ℂ} {x y t z : ℂ} {r : ℝ}

theorem bijection (hu : IsOpen U) (hp : IsConnected U) (hd : IsOpen D) (hc : Convex ℝ D)
    (hm : MapsTo F U D) (hb : closure U ∩ F ⁻¹' D ⊆ U)
    (hk : IsCompact (closure U)) (hf : ContinuousOn F (closure U))
    (hl : IsLocalHomeomorphOn F U) : BijOn F U D := by
  obtain ⟨x,hx⟩ := hp.nonempty
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hp.isPreconnected
  let : ContractibleSpace D := hc.contractibleSpace ⟨_,hm hx⟩
  let : LocallyPathConnectedSpace D := hd.locallyPathConnectedSpace
  let g := (closure U).domRestrict F
  have he : IsCoveringMap (D.restrictPreimage g) :=
    (cover_closure hu hk hf hl hb).isCoveringMap_restrictPreimage D
  let j : U → (g ⁻¹' D : Set (closure U)) := fun z =>
    ⟨⟨z.val,subset_closure z.property⟩,hm z.property⟩
  have hj : Continuous j :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _
  have hi : Injective j := fun _ _ h => Subtype.ext (congrArg (fun w => w.val.val) h)
  obtain ⟨hin,hs⟩ := simple he hj hi ⟨x,hx⟩
  refine ⟨hm,fun a ha b h' hh => ?_,fun y hy => ?_⟩
  · have hh' : (⟨a,ha⟩ : U) = ⟨b,h'⟩ := hin (Subtype.ext hh)
    exact congrArg Subtype.val hh'
  · obtain ⟨z,hz⟩ := hs ⟨y,hy⟩
    exact ⟨z.val.val,hb ⟨z.val.property,z.property⟩,congrArg Subtype.val hz⟩

theorem open_image (hu : IsOpen U) (hl : IsLocalHomeomorphOn F U) : IsOpen (F '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨e,he,rfl⟩ := hl z hz
  exact e.image_mem_nhds he (hu.mem_nhds hz)

theorem open_iff (hu : IsOpen U) (hl : IsLocalHomeomorphOn F U)
    (hs : SurjOn F U D) (hv : V ⊆ D) : IsOpen V ↔ IsOpen (F ⁻¹' V ∩ U) := by
  constructor
  · intro h
    rw [inter_comm]
    exact (continuousOn_open_iff hu).mp hl.continuousOn _ h
  · intro h
    have hh := open_image h (hl.mono inter_subset_right)
    rw [show F '' (F ⁻¹' V ∩ U) = V from by
      ext y
      exact ⟨by rintro ⟨z,⟨hz,_⟩,rfl⟩; exact hz,fun hy => by
        obtain ⟨z,hz,rfl⟩ := hs (hv hy); exact ⟨z,⟨hy,hz⟩,rfl⟩⟩] at hh
    exact hh

end LeanLibrary.ProperInverseDisk
