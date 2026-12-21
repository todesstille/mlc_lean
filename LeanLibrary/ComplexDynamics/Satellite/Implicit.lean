module

public import LeanLibrary.ComplexDynamics.Satellite.Defs

public section

namespace LeanLibrary.Satellite

open Function Metric Filter Set
open scoped Topology

theorem fixed_branch {f : Family} {c : ℂ}
    (hf : AnalyticAt ℂ (uncurry f) (0, c)) (hc : f 0 c = c)
    (hd : deriv (f 0) c ≠ 1) :
    ∃ a : ℂ → ℂ, Parent f c a ∧
      ∀ᶠ p in 𝓝 ((0, c) : ℂ × ℂ), f p.1 p.2 = p.2 ↔ a p.1 = p.2 := by
  -- BEGIN PROOF
  let H : ℂ × ℂ → ℂ := fun p => f p.1 p.2 - p.2
  have hH : AnalyticAt ℂ H (0, c) := hf.fun_sub analyticAt_snd
  have hH0 : H (0, c) = 0 := sub_eq_zero.mpr hc
  have hfc : DifferentiableAt ℂ (f 0) c := hf.curry_right.differentiableAt
  have hpartial : deriv (fun z => H (0, z)) c ≠ 0 := by
    have h : HasDerivAt (fun z => H (0, z)) (deriv (f 0) c - 1) c :=
      hfc.hasDerivAt.fun_sub (hasDerivAt_id' c)
    rw [h.deriv]
    exact sub_ne_zero.mpr hd
  obtain ⟨a, ha, ha0, hfixed, hunique⟩ :=
    hH.exists_analyticAt_eventually_eq_zero_iff hH0 hpartial
  refine ⟨a, ⟨ha, ha0, ?_⟩, ?_⟩
  · exact hfixed.mono fun t ht => sub_eq_zero.mp ht
  · exact hunique.mono fun p hp => sub_eq_zero.symm.trans hp
  -- END PROOF

end LeanLibrary.Satellite
