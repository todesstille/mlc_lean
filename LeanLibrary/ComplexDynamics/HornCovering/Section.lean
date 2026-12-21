module

public import LeanLibrary.ComplexDynamics.HornCovering.Lifts

/-! HornCovering — Section. -/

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

/-- A section through a regular point is the full sheet through that point. -/
theorem inverse_sheet (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f (f ⁻¹' U)) (he : f x ∈ U) (hd : deriv f x ≠ 0)
    (hg : AnalyticOnNhd ℂ g U) (hi : g (f x) = x) (hb : ∀ w ∈ U, f (g w) = w) :
    BijOn f (connectedComponentIn (f ⁻¹' U) x) U := by
  let V := connectedComponentIn (f ⁻¹' U) x
  have hx : x ∈ V := mem_connectedComponentIn he
  have hm : MapsTo f V U := fun _ hz => connectedComponentIn_subset (f ⁻¹' U) x hz
  have ha := hf x he
  have hh : g ∘ f =ᶠ[𝓝 x] id := by
    obtain ⟨S,hs,hS⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).mpr hd
    have hu := (hg _ he).continuousAt.comp ha.continuousAt
    filter_upwards [hs,ha.continuousAt.eventually (ho.eventually_mem he),
      hu.eventually (show S ∈ 𝓝 ((g ∘ f) x) by simpa [hi])] with z hz hz' hz''
    exact hS hz'' hz (hb _ hz')
  have hp := (hg.comp (hf.mono (connectedComponentIn_subset _ _)) hm
    ).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
      isPreconnected_connectedComponentIn hx hh
  have hs : g '' U ⊆ V := (hc.image _ hg.continuousOn).subset_connectedComponentIn
    ⟨_,he,hi⟩ (by rintro _ ⟨w,hw,rfl⟩; exact show f (g w) ∈ U by rw [hb w hw]; exact hw)
  refine ⟨hm,fun u hu v hv e => ?_,fun y hy => ⟨g y,hs (mem_image_of_mem _ hy),hb _ hy⟩⟩
  exact (hp hu).symm.trans ((congrArg g e).trans (hp hv))

theorem covered_by_lifts (ho : IsOpen D) (hf : AnalyticOnNhd ℂ f (f ⁻¹' D))
    (hd : ∀ x ∈ f ⁻¹' D, deriv f x ≠ 0)
    (hl : ∀ (U : Set ℂ), IsOpen U → Convex ℝ U → U ⊆ D → ∀ x : ℂ, f x ∈ U →
      ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ g (f x) = x ∧ ∀ z ∈ U, f (g z) = z) :
    IsCoveringMapOn f D := by
  intro y hy
  obtain ⟨b,hb,hb'⟩ := Metric.isOpen_iff.mp ho y hy
  refine sheets isOpen_ball (mem_ball_self hb) ((local_chart hf hd).mono (preimage_mono hb')) ?_
  intro x hx
  obtain ⟨g,hg,hi,he⟩ := hl _ isOpen_ball (convex_ball _ _) hb' x hx
  exact inverse_sheet isOpen_ball isPreconnected_ball (hf.mono (preimage_mono hb'))
    hx (hd _ (hb' hx)) hg hi he

end LeanLibrary.HornCovering
