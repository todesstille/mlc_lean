module

public import LeanLibrary.ComplexDynamics.InouShishikura.Preparation

public section

namespace LeanLibrary.InouShishikura

open Set Metric Filter
open scoped Topology

/-- The jets of diskParam at 0 are 0, -2, 4 and those of model are 0, 1, 4. Use
iteratedDeriv_comp_two or differentiate locally, with the denominator nonzero near zero. -/
theorem diskParam_jets :
    diskParam 0 = 0 ∧ deriv diskParam 0 = -2 ∧
      AnalyticAt ℂ (model ∘ diskParam) 0 ∧
      deriv (model ∘ diskParam) 0 = -2 ∧
      iteratedDeriv 2 (model ∘ diskParam) 0 = 20 := by
  -- BEGIN PROOF
  let u : ℂ → ℂ := fun z => 1 + z / 2
  have hmFormula : diskParam = (fun z => -2 * z / u z ^ 2) := by
    rfl
  have hu0 : u 0 ≠ 0 := by norm_num [u]
  have hu : AnalyticAt ℂ u 0 :=
    (analyticAt_const (v := (1 : ℂ))).fun_add
      (analyticAt_id.fun_div (analyticAt_const (v := (2 : ℂ))) (by norm_num))
  have hm : AnalyticAt ℂ diskParam 0 := by
    rw [hmFormula]
    exact ((analyticAt_const (v := (-2 : ℂ))).fun_mul analyticAt_id).fun_div
      (hu.fun_pow 2) (pow_ne_zero 2 hu0)
  have hP (z : ℂ) : AnalyticAt ℂ model z :=
    analyticAt_id.fun_mul (((analyticAt_const (v := (1 : ℂ))).fun_add
      analyticAt_id).fun_pow 2)
  have hm0 : diskParam 0 = 0 := by simp [hmFormula]
  have hu' (z : ℂ) : HasDerivAt u (1 / 2) z :=
    ((hasDerivAt_id' z).div_const 2).const_add 1
  have hm' (z : ℂ) (hz : u z ≠ 0) :
      HasDerivAt diskParam ((z - 2) / u z ^ 3) z := by
    rw [hmFormula]
    refine (((hasDerivAt_id' z).const_mul (-2)).fun_div ((hu' z).pow 2)
      (pow_ne_zero 2 hz)).congr_deriv ?_
    dsimp [u] at hz ⊢
    norm_num
    field_simp [hz]
    ring
  have hm1 : deriv diskParam 0 = -2 := by
    simpa [u] using (hm' 0 hu0).deriv
  have hmEq : deriv diskParam =ᶠ[𝓝 0] fun z => (z - 2) / u z ^ 3 := by
    filter_upwards [hu.continuousAt.eventually_ne hu0] with z hz
    exact (hm' z hz).deriv
  have hm2 : iteratedDeriv 2 diskParam 0 = 4 := by
    change iteratedDeriv (1 + 1) diskParam 0 = 4
    rw [iteratedDeriv_succ, iteratedDeriv_one, hmEq.deriv_eq]
    exact (((hasDerivAt_id' (0 : ℂ)).sub_const 2).fun_div ((hu' 0).pow 3)
      (pow_ne_zero 3 hu0)).deriv.trans (by norm_num [u])
  have hP' (z : ℂ) : HasDerivAt model (1 + 4 * z + 3 * z ^ 2) z := by
    refine ((hasDerivAt_id' z).mul (((hasDerivAt_id' z).const_add 1).pow 2)).congr_deriv ?_
    dsimp
    ring
  have hP1 : deriv model 0 = 1 := by simpa using (hP' 0).deriv
  have hP2 : iteratedDeriv 2 model 0 = 4 := by
    have hEq : deriv model = fun z => 1 + 4 * z + 3 * z ^ 2 :=
      funext fun z => (hP' z).deriv
    change iteratedDeriv (1 + 1) model 0 = 4
    rw [iteratedDeriv_succ, iteratedDeriv_one, hEq]
    exact ((((hasDerivAt_id' (0 : ℂ)).const_mul 4).const_add 1).add
      (((hasDerivAt_id' (0 : ℂ)).pow 2).const_mul 3)).deriv.trans (by norm_num)
  refine ⟨hm0, hm1, (hP _).comp hm, ?_, ?_⟩
  · rw [deriv_comp 0 (hP _).differentiableAt hm.differentiableAt, hm0, hP1, hm1, one_mul]
  · rw [iteratedDeriv_comp_two (hP _).contDiffAt hm.contDiffAt, hm0, hP1, hP2, hm1, hm2]
    norm_num
  -- END PROOF

end LeanLibrary.InouShishikura
