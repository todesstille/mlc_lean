module

public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Defs

public section

namespace LeanLibrary.InouShishikuraDomain

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem critical_jets : model sourcePoint = criticalValue ∧ deriv model sourcePoint = 0 ∧
      iteratedDeriv 2 model sourcePoint = 2 := by
  -- BEGIN PROOF
  have hfun : deriv model = (fun z : ℂ => (1 + z) * (1 + 3 * z)) := by
    funext z
    have hshift : HasDerivAt (fun w : ℂ => 1 + w) 1 z := (hasDerivAt_id' z).const_add 1
    have hpow : HasDerivAt (fun w : ℂ => (1 + w) ^ 2) (2 * (1 + z)) z := by
      simpa using hshift.fun_pow 2
    change deriv (fun w : ℂ => w * (1 + w) ^ 2) z = _
    rw [((hasDerivAt_id' z).fun_mul hpow).deriv]
    ring
  refine ⟨by norm_num [model, sourcePoint, criticalValue], ?_, ?_⟩
  · rw [hfun]
    norm_num [sourcePoint]
  · have hleft : HasDerivAt (fun w : ℂ => 1 + w) 1 sourcePoint :=
      (hasDerivAt_id' sourcePoint).const_add 1
    have hright : HasDerivAt (fun w : ℂ => 1 + 3 * w) 3 sourcePoint := by
      simpa only [mul_one] using ((hasDerivAt_id' sourcePoint).const_mul 3).const_add 1
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      hfun, (hleft.fun_mul hright).deriv]
    norm_num [sourcePoint]
  -- END PROOF

end LeanLibrary.InouShishikuraDomain
