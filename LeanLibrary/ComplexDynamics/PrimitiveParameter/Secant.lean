module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem parameter_secant (c : ℂ) (p : ℕ) :
    ∃ U : ℂ × ℂ → ℂ, (∀ w, AnalyticAt ℂ U w) ∧
      (∀ t z, family c p t z - family c p 0 z = t * U (t,z)) ∧
      ∀ z, U (0,z) = response c p z := by
  -- BEGIN PROOF
  have existsSecant (n : ℕ) :
      ∃ U : ℂ × ℂ → ℂ, (∀ w, AnalyticAt ℂ U w) ∧
        ∀ t z, family c n t z - family c n 0 z = t * U (t, z) := by
    induction n with
    | zero =>
      exact ⟨fun _ => 0, fun _ => analyticAt_const, fun t z => by simp [family]⟩
    | succ n ih =>
      obtain ⟨U, hU, hdiff⟩ := ih
      let V (w : ℂ × ℂ) := U w * (family c n w.1 w.2 + family c n 0 w.2) + 1
      refine ⟨V, ?_, ?_⟩
      · intro w
        have hslice : AnalyticAt ℂ (fun w : ℂ × ℂ => ((0 : ℂ), w.2)) w :=
          analyticAt_const.prod analyticAt_snd
        have hfixed : AnalyticAt ℂ (fun w : ℂ × ℂ => family c n 0 w.2) w :=
          (analytic_family c n (0, w.2)).comp_of_eq hslice rfl
        exact ((hU w).fun_mul ((analytic_family c n w).fun_add hfixed)).fun_add analyticAt_const
      · intro t z
        have hstep (s : ℂ) : family c (n + 1) s z = family c n s z ^ 2 + (c + s) := by
          simp only [family, iterate_succ_apply', quadraticMap_def]
        simp only [hstep, V]
        calc
          _ = (family c n t z - family c n 0 z) *
              (family c n t z + family c n 0 z) + t := by ring
          _ = _ := by rw [hdiff]; ring
  obtain ⟨U, hU, hdiff⟩ := existsSecant p
  refine ⟨U, hU, hdiff, ?_⟩
  intro z
  have hleft : HasDerivAt (fun t => family c p t z - family c p 0 z) (response c p z) 0 :=
    (analytic_family c p (0, z)).curry_left.differentiableAt.hasDerivAt.sub_const _
  have hright : HasDerivAt (fun t => t * U (t, z)) (U (0, z)) 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).fun_mul
      (hU (0, z)).curry_left.differentiableAt.hasDerivAt
  have heq : (fun t => family c p t z - family c p 0 z) = (fun t => t * U (t, z)) :=
    funext fun t => hdiff t z
  rw [← heq] at hright
  exact hright.unique hleft
  -- END PROOF

end LeanLibrary.PrimitiveParameter
