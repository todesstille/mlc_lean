module

public import LeanLibrary.ComplexDynamics.Satellite.Defs

public section

namespace LeanLibrary.Satellite

open Function Metric Filter Set
open scoped Topology

theorem analytic_step {f : Family} {c : ℂ}
    (hf : AnalyticAt ℂ (uncurry f) (0, c)) (hc : f 0 c = c) (n : ℕ) :
    AnalyticAt ℂ (step f n) (0, c) := by
  -- BEGIN PROOF
  induction n with
  | zero =>
    have hstep : step f 0 = (fun p => p.2) := by
      funext p
      exact Function.iterate_zero_apply (f p.1) p.2
    rw [hstep]
    exact analyticAt_snd
  | succ n ih =>
    have hstep : step f (n + 1) = uncurry f ∘ (fun p => (p.1, step f n p)) := by
      funext p
      exact Function.iterate_succ_apply' (f p.1) n p.2
    have hcenter : ((0, step f n (0, c)) : ℂ × ℂ) = (0, c) := by
      have hfixed : step f n (0, c) = c := (show IsFixedPt (f 0) c from hc).iterate n
      rw [hfixed]
    rw [hstep]
    exact hf.comp_of_eq (analyticAt_fst.prod ih) hcenter
  -- END PROOF

end LeanLibrary.Satellite
