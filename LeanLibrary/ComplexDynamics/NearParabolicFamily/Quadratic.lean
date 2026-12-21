module

public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Defs

public section

namespace LeanLibrary.NearParabolicFamily

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

theorem quadratic_base : BaseData Qzero := by
  -- BEGIN PROOF
  have ha (z : ℂ) : AnalyticAt ℂ Qzero z :=
    analyticAt_id.fun_add (analyticAt_const.fun_mul (analyticAt_id.pow 2))
  have hD (z : ℂ) : deriv Qzero z = 1 + (27/8)*z := by
    change deriv (fun w : ℂ ↦ w + (27/16)*w^2) z = _
    rw [deriv_fun_add differentiableAt_id ((differentiableAt_id.pow 2).const_mul _),
      deriv_id'', deriv_const_mul_field, ((hasDerivAt_id' z).fun_pow 2).deriv]
    ring
  refine ⟨fun z _ ↦ ha z, ?_, by simp [Qzero], ?_, ?_⟩
  · intro z hz
    have hz' := (mem_ball_zero_iff.mp hz).le
    have hz₂ := pow_le_pow_left₀ (norm_nonneg z) hz' 2
    calc
      ‖Qzero z‖ ≤ ‖z‖ + ‖(27/16 : ℂ)*z^2‖ := norm_add_le _ _
      _ = ‖z‖ + (27/16)*‖z‖^2 := by rw [norm_mul, norm_div, Complex.norm_pow]; norm_num
      _ ≤ 648 := by linarith only [hz', hz₂]
  · rw [hD]
    ring
  · rw [funext hD, deriv_const_add, deriv_const_mul_field, deriv_id'', mul_one, norm_div]
    norm_num
  -- END PROOF

end LeanLibrary.NearParabolicFamily
