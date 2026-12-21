module

public import LeanLibrary.ComplexDynamics.AbelContinuation.Defs

public section

namespace LeanLibrary.AbelContinuation

open Complex Function Filter Metric Set Topology Dynamics
open scoped Topology

theorem analytic_along {h : ℂ → ℂ} {U P : Set ℂ} (hU : Absorbed h U P) (n : ℕ) :
    AnalyticOnNhd ℂ (h^[n]) U := by
  -- BEGIN PROOF
  induction n with
  | zero => exact fun _ _ => analyticAt_id
  | succ n ih =>
    intro z hz
    rw [iterate_succ']
    exact (hU.analytic _ (hU.invariant.iterate n hz)).comp_of_eq (ih z hz) rfl
  -- END PROOF

end LeanLibrary.AbelContinuation
