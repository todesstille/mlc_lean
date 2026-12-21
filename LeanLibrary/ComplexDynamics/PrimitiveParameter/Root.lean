module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem analytic_square_root {H : ℂ → ℂ} {a : ℂ}
    (ha : AnalyticAt ℂ H a) (hn : H a ≠ 0) :
    ∃ s : ℂ → ℂ, AnalyticAt ℂ s a ∧ s a ≠ 0 ∧ ∀ᶠ l in 𝓝 a, s l ^ 2 = H l := by
  -- BEGIN PROOF
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq (H a) (n := 2) (by decide)
  have hq₀ : q ≠ 0 := by
    intro hz
    exact hn (hq.symm.trans (by simp [hz]))
  let F : ℂ × ℂ → ℂ := fun w ↦ w.2 ^ 2 - H w.1
  have hF : AnalyticAt ℂ F (a, q) :=
    (analyticAt_snd.pow 2).fun_sub (ha.comp_of_eq analyticAt_fst rfl)
  have hzero : F (a, q) = 0 := sub_eq_zero.mpr hq
  have hder : HasDerivAt (fun w : ℂ ↦ w ^ 2 - H a) (2 * q) q := by
    simpa using ((hasDerivAt_id' q).pow 2).sub_const (H a)
  have hpartial : deriv (fun w ↦ F (a, w)) q ≠ 0 := by
    change deriv (fun w : ℂ ↦ w ^ 2 - H a) q ≠ 0
    rw [hder.deriv]
    exact mul_ne_zero two_ne_zero hq₀
  obtain ⟨s, hs, hs₀, hsq, _⟩ := hF.exists_analyticAt_eventually_eq_zero_iff hzero hpartial
  exact ⟨s, hs, hs₀.trans_ne hq₀, hsq.mono (fun l hl ↦ sub_eq_zero.mp hl)⟩
  -- END PROOF

end LeanLibrary.PrimitiveParameter
