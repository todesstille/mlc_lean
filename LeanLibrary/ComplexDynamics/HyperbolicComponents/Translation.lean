module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem translate_local {p : ℕ} {c : ℂ} {f : ℂ → ℂ}
    (ha : AnalyticAt ℂ f 0) (hd : deriv f 0 ≠ 0)
    (he : ∀ᶠ t in 𝓝 (0 : ℂ), c+t ∈ locus p ∧ mu p (c+t) = f t) :
    locus p ∈ 𝓝 c ∧ AnalyticAt ℂ (mu p) c ∧ deriv (mu p) c ≠ 0 := by
  -- BEGIN PROOF
  have hshift : HasDerivAt (fun a : ℂ ↦ a - c) 1 c := (hasDerivAt_id' c).sub_const c
  have htend : Tendsto (fun a : ℂ ↦ a - c) (𝓝 c) (𝓝 0) := by
    simpa only [sub_self] using hshift.continuousAt.tendsto
  have hnear : ∀ᶠ a in 𝓝 c, a ∈ locus p ∧ mu p a = f (a - c) :=
    (htend.eventually he).mono (fun a h ↦ by
      simpa only [add_comm c (a - c), sub_add_cancel] using h)
  have heq : mu p =ᶠ[𝓝 c] f ∘ (fun a ↦ a - c) := hnear.mono (fun _ h ↦ h.2)
  have htrans : AnalyticAt ℂ (fun a ↦ a - c) c := analyticAt_id.fun_sub analyticAt_const
  have hcomp := ha.comp_of_eq htrans (sub_self c)
  have hder := ha.differentiableAt.hasDerivAt.comp_of_eq c hshift (sub_self c).symm
  have hmu := hder.congr_of_eventuallyEq heq
  refine ⟨hnear.mono (fun _ h ↦ h.1), hcomp.congr heq.symm, ?_⟩
  rwa [hmu.deriv, mul_one]
  -- END PROOF

end LeanLibrary.HyperbolicComponents
