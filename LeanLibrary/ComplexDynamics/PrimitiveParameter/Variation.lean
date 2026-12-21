module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem response_recurrence (c a : ℂ) :
    response c 0 a = 0 ∧ ∀ i : ℕ,
      response c (i+1) a = 2 * (quadraticMap c)^[i] a * response c i a + 1 := by
  -- BEGIN PROOF
  constructor
  · exact (hasDerivAt_const (0 : ℂ) a).deriv
  · intro i
    have hnext : (fun t => family c (i + 1) t a) =
        (fun t => family c i t a ^ 2 + (c + t)) := by
      funext t
      simp only [family, iterate_succ_apply', quadraticMap_def]
    have hi : HasDerivAt (fun t => family c i t a) (response c i a) 0 :=
      (analytic_family c i (0, a)).curry_left.differentiableAt.hasDerivAt
    have hparam := (hasDerivAt_id' (0 : ℂ)).const_add c
    rw [response, hnext]
    simpa [family] using ((hi.fun_pow 2).fun_add hparam).deriv
  -- END PROOF

end LeanLibrary.PrimitiveParameter
