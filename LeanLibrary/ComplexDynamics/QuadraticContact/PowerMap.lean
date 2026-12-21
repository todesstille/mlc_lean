module

public import LeanLibrary.ComplexDynamics.QuadraticContact.ParameterPolynomial

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem specialize_zero (n : ℕ) :
    specialized 0 n = (Polynomial.X : Polynomial ℂ) ^ (2 ^ n) - Polynomial.X := by
  -- BEGIN PROOF
  apply Polynomial.funext
  intro z
  rw [specialized, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_polyIterate,
    eval_quadraticPoly_eq_quadraticMap, Polynomial.eval_pow, Polynomial.eval_X]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', quadraticMap_def, add_zero, ih, pow_succ (2 : ℕ), pow_mul]
  -- END PROOF

end LeanLibrary.QuadraticContact
