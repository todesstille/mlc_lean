module

public import LeanLibrary.ComplexDynamics.HornCovering.Coordinates

/-! HornCovering — DiskLift. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornCovering

open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {U V D : Set ℂ} {x y t z : ℂ} {r : ℝ}

open LeanLibrary.ProperInverseDisk

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LogarithmicRotation LeanLibrary.HornNormalization
open LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

variable {f g h : ℂ → ℂ}

theorem analytic_lift (ho : IsOpen U) (hf : IsCoveringMapOn f D)
    (ha : AnalyticOnNhd ℂ f (f ⁻¹' D)) (hg : AnalyticOnNhd ℂ g U)
    (hm : MapsTo g U D) (hh : ContinuousOn h U) (he : ∀ w ∈ U, f (h w) = g w) :
    AnalyticOnNhd ℂ h U := by
  apply DifferentiableOn.analyticOnNhd _ ho
  intro w hw
  have hx : h w ∈ f ⁻¹' D := show f (h w) ∈ D from (he w hw).symm ▸ hm hw
  have hp := ha _ hx
  obtain ⟨e,he',hc⟩ := hf.isLocalHomeomorphOn _ hx
  have hn := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hp).mp
    ⟨_,e.open_source.mem_nhds he',by rw [hc]; exact e.injOn⟩
  have hl := (hp.hasStrictDerivAt.to_localInverse hn).hasDerivAt.differentiableAt
  rw [he w hw] at hl
  have ht := hl.comp w (hg w hw).differentiableAt
  apply DifferentiableAt.differentiableWithinAt
  apply ht.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hw,(hh.continuousAt (ho.mem_nhds hw)).eventually
    (hp.hasStrictDerivAt.eventually_left_inverse hn)] with z hz ha'
  rw [comp_apply,← he z hz]
  exact ha'.symm

theorem lift_convex (ho : IsOpen U) (hc : Convex ℝ U)
    (hf : IsCoveringMapOn f D) (ha : AnalyticOnNhd ℂ f (f ⁻¹' D))
    (hg : AnalyticOnNhd ℂ g U) (hm : MapsTo g U D) (hx : x ∈ U) (he : f y = g x) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h U ∧ h x = y ∧
      MapsTo h U (f ⁻¹' D) ∧ ∀ z ∈ U, f (h z) = g z := by
  classical
  let : ContractibleSpace U := hc.contractibleSpace ⟨x,hx⟩
  let : LocallyPathConnectedSpace U := ho.locallyPathConnectedSpace
  let G : C(U,D) := ⟨fun z => ⟨g z,hm z.property⟩,
    (continuousOn_iff_continuous_domRestrict.mp hg.continuousOn).subtype_mk _⟩
  have hy : y ∈ f ⁻¹' D := show f y ∈ D from he.symm ▸ hm hx
  obtain ⟨H,⟨he',hp⟩,_⟩ := (hf.isCoveringMap_restrictPreimage D).existsUnique_continuousMap_lifts
    G ⟨x,hx⟩ ⟨y,hy⟩ (Subtype.ext he)
  let h (z : ℂ) := if hz : z ∈ U then (H ⟨z,hz⟩).val else 0
  have hh (z : ℂ) (hz : z ∈ U) : h z = (H ⟨z,hz⟩).val := dite_eq_left hz
  have hi : ContinuousOn h U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    rw [show U.domRestrict h = Subtype.val ∘ H from funext fun z => hh z z.property]
    exact continuous_subtype_val.comp H.continuous
  have hr (z : ℂ) (hz : z ∈ U) : f (h z) = g z := by
    rw [hh z hz]
    exact congrArg Subtype.val (congrFun hp ⟨z,hz⟩)
  exact ⟨h,analytic_lift ho hf ha hg hm hi hr,(hh _ hx).trans (congrArg Subtype.val he'),
    fun z hz => (hh _ hz).symm ▸ (H ⟨z,hz⟩).property,hr⟩

end LeanLibrary.HornCovering
