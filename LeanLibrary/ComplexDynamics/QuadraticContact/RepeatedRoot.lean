module

public import LeanLibrary.ComplexDynamics.QuadraticContact.ParameterPolynomial

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem unit_not_separable {c z : ℂ} {n : ℕ}
    (hfix : (quadraticMap c)^[n] z = z)
    (hu : deriv ((quadraticMap c)^[n]) z = 1) :
    ¬ (specialized c n).Separable := by
  -- BEGIN PROOF
  let P := specialized c n
  have heval : (fun w => P.eval w) = (fun w => (quadraticMap c)^[n] w - w) := by
    funext w
    change (specialized c n).eval w = _
    rw [specialized, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_polyIterate,
      eval_quadraticPoly_eq_quadraticMap]
  have hzero : P.eval z = 0 := by
    simpa only [hfix, sub_self] using congrFun heval z
  have hderiv := (((differentiable_quadraticMap c).iterate n z).hasDerivAt).fun_sub
    (hasDerivAt_id' z)
  rw [← heval, hu, sub_self] at hderiv
  have hzero' : P.derivative.eval z = 0 := (P.hasDerivAt z).unique hderiv
  intro hsep
  obtain ⟨A, B, hbezout⟩ := (Polynomial.separable_def P).mp hsep
  have h := congrArg (Polynomial.eval z) hbezout
  simp [hzero, hzero'] at h
  -- END PROOF

end LeanLibrary.QuadraticContact
