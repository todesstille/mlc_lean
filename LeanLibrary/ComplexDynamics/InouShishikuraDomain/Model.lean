module

public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Defs

public section

namespace LeanLibrary.InouShishikuraDomain

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem model_deriv (z : ℂ) : AnalyticAt ℂ model z ∧ deriv model z = (1+z)*(1+3*z) := by
  -- BEGIN PROOF
  refine ⟨analyticAt_id.fun_mul ((analyticAt_const.fun_add analyticAt_id).fun_pow 2), ?_⟩
  have hshift : HasDerivAt (fun w : ℂ => 1 + w) 1 z := (hasDerivAt_id' z).const_add 1
  have hpow : HasDerivAt (fun w : ℂ => (1 + w) ^ 2) (2 * (1 + z)) z := by
    simpa using hshift.fun_pow 2
  change deriv (fun w : ℂ => w * (1 + w) ^ 2) z = _
  rw [((hasDerivAt_id' z).fun_mul hpow).deriv]
  ring
  -- END PROOF

end LeanLibrary.InouShishikuraDomain
