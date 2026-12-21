module

public import LeanLibrary.ComplexDynamics.Beltrami.Exponent
public import LeanLibrary.ComplexDynamics.Beltrami.Resolvent
import TauCeti.MeasureTheory.Integral.RieszThorin
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-! An Lp Beurling bound close to one, with a choice of p > 2 uniform in the coefficient. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Beltrami

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

theorem interpolate {p : ℝ≥0∞} {C : ℝ≥0} {θ : ℝ}
    (T : PlaneLp 2 →L[ℂ] PlaneLp 2) (hT : ‖T‖ ≤ 1) (hc : 0 < C)
    (hC : ∀ u : PlaneLp 2, eLpNorm (T u) 4 volume ≤ C * eLpNorm u 4 volume)
    (hθ : θ ∈ Ioo (0:ℝ) 1) (hp : 2 < p) (ht : p ≠ ∞)
    (he : p⁻¹ = ENNReal.ofReal (1-θ) * 2⁻¹ + ENNReal.ofReal θ * 4⁻¹) :
    ∀ u : PlaneLp 2, eLpNorm (T u) p volume ≤ ↑(C^θ) * eLpNorm u p volume := by
  obtain ⟨U,hU⟩ := simple_extension T
  have ha (f : SimpleFunc ℂ ℂ) : eLpNorm (U f) 2 volume ≤
      ((1:ℝ≥0):ℝ≥0∞) * eLpNorm f 2 volume := by
    by_cases hf : MemLp f 2 volume
    · rw [hU _ hf]
      exact (T.eLpNorm_apply_le_of_norm_le (M:=1) (by simpa using hT) (hf.toLp f)).trans_eq
        (by rw [eLpNorm_congr_ae hf.coeFn_toLp])
    · simp [SimpleFunc.eLpNorm_eq_top_of_not_memLp two_ne_zero ENNReal.ofNat_ne_top hf]
  have hb (f : SimpleFunc ℂ ℂ) : eLpNorm (U f) 4 volume ≤ ↑C * eLpNorm f 4 volume := by
    by_cases hf : MemLp f 2 volume
    · rw [hU _ hf]
      exact (hC (hf.toLp f)).trans_eq (by rw [eLpNorm_congr_ae hf.coeFn_toLp])
    · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp (by norm_num : (4:ℝ≥0∞) ≠ 0)
        ENNReal.ofNat_ne_top hf,ENNReal.mul_top (by exact_mod_cast hc.ne')]
      exact le_top
  intro u
  by_cases hu : MemLp u p volume
  · refine T.eLpNorm_apply_le_of_forall_simpleFunc ENNReal.ofNat_ne_top
      (one_le_two.trans hp.le) ht (fun f hf => ?_) u hu
    have hh := eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top
      (by norm_num) (by norm_num) hθ he he ht ha hb f
    rw [hU _ hf,NNReal.one_rpow,one_mul] at hh
    exact hh
  · rw [memLp_iff,not_lt,top_le_iff] at hu
    rw [hu,ENNReal.mul_top (by exact_mod_cast (NNReal.rpow_pos (p:=θ) hc).ne')]
    exact le_top

/-- Uniform in the support and all other features of the coefficient. -/
theorem beurling_exponent {k : ℝ≥0} (hk : k < 1) :
    ∃ (p q : ℝ≥0∞) (C : ℝ≥0) (hp : 2 < p) (ht : p ≠ ∞),
      q < 2 ∧ p.HolderConjugate q ∧ k*C < 1 ∧
        ∀ _ : Fact (1 ≤ p), ‖beurlingLp (F:=ℂ) p (lt_trans (by norm_num) hp) ht‖ ≤ C := by
  obtain ⟨A,hA⟩ := exists_eLpNorm_beurlingL2_le (F:=ℂ) (p:=4) (by norm_num) (by norm_num)
  have hc : 0 < A+1 := by positivity
  obtain ⟨θ,p,q,hθ,hp,ht,hq,hc',he,hh⟩ := exponent_choice hk hc
  refine ⟨p,q,(A+1)^θ,hp,ht,hq,hc',hh,fun _ => norm_beurlingLp_le _ _ ?_⟩
  apply interpolate _ norm_beurlingL2_le hc _ hθ hp ht he
  intro u
  exact (hA u).trans (mul_le_mul_left (by exact_mod_cast (le_self_add : A ≤ A+1)) _)

end LeanLibrary.Beltrami
