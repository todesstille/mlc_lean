module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Defs

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem analytic_family (c : ℂ) (p : ℕ) :
    ∀ x : ℂ × ℂ, AnalyticAt ℂ (uncurry (family c p)) x := by
  -- BEGIN PROOF
  induction p with
  | zero =>
    have hzero : uncurry (family c 0) = (fun w => w.2) := by
      funext w
      exact Function.iterate_zero_apply (quadraticMap (c + w.1)) w.2
    rw [hzero]
    exact fun _ => analyticAt_snd
  | succ p ih =>
    have hsucc : uncurry (family c (p + 1)) =
        (fun w => (uncurry (family c p) w) ^ 2 + (c + w.1)) := by
      funext w
      change (quadraticMap (c + w.1))^[p + 1] w.2 =
        ((quadraticMap (c + w.1))^[p] w.2) ^ 2 + (c + w.1)
      rw [Function.iterate_succ_apply', quadraticMap_def]
    rw [hsucc]
    intro x
    have hconst : AnalyticAt ℂ (fun _ : ℂ × ℂ => c) x := analyticAt_const
    exact ((ih x).fun_pow 2).fun_add (hconst.fun_add analyticAt_fst)
  -- END PROOF

end LeanLibrary.QuadraticContact
