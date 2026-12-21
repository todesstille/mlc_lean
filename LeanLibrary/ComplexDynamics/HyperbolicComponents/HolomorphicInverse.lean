module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem analytic_inverse {f g : ℂ → ℂ} {H : Set ℂ}
    (ho : IsOpen H) (ha : AnalyticOnNhd ℂ f H) (hd : ∀ z ∈ H, deriv f z ≠ 0)
    (hg : MapsTo g disk H) (hl : LeftInvOn g f H) (hr : LeftInvOn f g disk) :
    AnalyticOnNhd ℂ g disk ∧ ∀ l ∈ disk, deriv g l ≠ 0 := by
  -- BEGIN PROOF
  have hlocal (l : ℂ) (hlmem : l ∈ disk) : AnalyticAt ℂ g l ∧ deriv g l ≠ 0 := by
    let x := g l
    have hx : x ∈ H := hg hlmem
    have hfx : f x = l := hr hlmem
    have he : g ∘ f =ᶠ[𝓝 x] id :=
      (ho.eventually_mem hx).mono (fun y hy ↦ hl hy)
    have hfa := ha x hx
    have hga : AnalyticAt ℂ g (f x) :=
      (analyticAt_comp_iff_of_deriv_ne_zero hfa (hd x hx)).mp (analyticAt_id.congr he.symm)
    have hder : deriv (g ∘ f) x = 1 := he.deriv_eq.trans (deriv_id x)
    rw [deriv_comp x hga.differentiableAt hfa.differentiableAt, hfx] at hder
    refine ⟨hfx ▸ hga, fun hz ↦ ?_⟩
    rw [hz, zero_mul] at hder
    exact zero_ne_one hder
  exact ⟨fun l hlmem ↦ (hlocal l hlmem).1, fun l hlmem ↦ (hlocal l hlmem).2⟩
  -- END PROOF

end LeanLibrary.HyperbolicComponents
