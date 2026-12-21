module

public import LeanLibrary.ComplexDynamics.OrientedGerms.Degree

/-! OrientedGerms — Coordinates. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OrientedGerms

open Complex Function Set Filter Metric Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.StraightenedOrbits
variable {f g h u v : ℂ → ℂ} {x y z a b : ℂ} {r t R : ℝ} {n : ℕ}

open LeanLibrary.KoenigsGerms

open LeanLibrary.Surgery LeanLibrary.Tuning
variable {U V H J l : ℂ → ℂ} {Φ : ℂ ≃ₜ ℂ}

/-- The order is source (b) to target (a), as for the inverse of
the straightening in Part I. -/
structure Similar (H J : ℂ → ℂ) (b a : ℂ) : Prop where
  source : 1 < ‖b‖
  target : 1 < ‖a‖
  oriented : Direct H 0 0
  back : Direct J 0 0
  forward : ∀ᶠ z in 𝓝 (0:ℂ), H (b*z) = a*H z
  backward : ∀ᶠ z in 𝓝 (0:ℂ), J (a*z) = b*J z
  left : ∀ᶠ z in 𝓝 (0:ℂ), J (H z) = z
  right : ∀ᶠ z in 𝓝 (0:ℂ), H (J z) = z

theorem Similar.swap (h : Similar H J b a) : Similar J H a b :=
  ⟨h.target,h.source,h.back,h.oriented,h.backward,h.forward,h.right,h.left⟩

theorem regular_charts (h : PairAt f g x y a b Φ)
    (u₀ : Linear f x a u v) (u₁ : Linear g y b U V) :
    Similar (u ∘ Φ.symm ∘ V) (U ∘ Φ ∘ v) b a := by
  have hc : Direct Φ x y := Direct.plane h.qc h.match_pt
  have hc' : Direct Φ.symm y x := hc.reverse
    (by rw [← h.match_pt,Φ.symm_apply_apply])
    (.of_forall fun _ => Φ.symm.continuous.continuousAt) (.of_forall Φ.apply_symm_apply)
  have hu := Direct.tangent u₀.regular.analytic u₀.origin u₀.tangent
  have hU := Direct.tangent u₁.regular.analytic u₁.origin u₁.tangent
  have hv := Direct.tangent u₀.inverse u₀.center u₀.normal.deriv
  have hV := Direct.tangent u₁.inverse u₁.center u₁.normal.deriv
  have hp := hc'.comp hV
  have hq := hc.comp hv
  refine ⟨u₁.expands,u₀.expands,hu.comp hp,hU.comp hq,?_,?_,?_,?_⟩
  · filter_upwards [u₁.law',hp.tends.eventually h.germ,hp.tends.eventually u₀.law]
      with z hz hz' hd
    simp only [comp_apply,Φ.apply_symm_apply] at hz' hd ⊢
    rw [← hz,← hz',Φ.symm_apply_apply,hd]
  · filter_upwards [u₀.law',hv.tends.eventually h.germ,hq.tends.eventually u₁.law]
      with z hz hz' hd
    simp only [comp_apply] at hd ⊢
    rw [← hz,hz',hd]
  · filter_upwards [hp.tends.eventually u₀.regular.left,u₁.cancel] with z hz hz'
    simp only [comp_apply] at hz ⊢
    rw [hz,Φ.apply_symm_apply,hz']
  · filter_upwards [hq.tends.eventually u₁.regular.left,u₀.cancel] with z hz hz'
    simp only [comp_apply] at hz ⊢
    rw [hz,Φ.symm_apply_apply,hz']

end LeanLibrary.OrientedGerms
