module

public import LeanLibrary.ComplexDynamics.Beltrami.Simple
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The exponent depends only on the distortion bound. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Beltrami

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology

theorem exponent_choice {k C : ℝ≥0} (hk : k < 1) (hC : 0 < C) :
    ∃ (θ : ℝ) (p q : ℝ≥0∞), θ ∈ Ioo (0:ℝ) 1 ∧ 2 < p ∧ p ≠ ∞ ∧ q < 2 ∧
      p.HolderConjugate q ∧
      p⁻¹ = ENNReal.ofReal (1-θ) * 2⁻¹ + ENNReal.ofReal θ * 4⁻¹ ∧ k * C^θ < 1 := by
  have hc : Continuous (fun t : ℝ => (k : ℝ) * (C : ℝ)^t) :=
    continuous_const.mul (Real.continuous_const_rpow (by positivity))
  have hl : ∀ᶠ t : ℝ in 𝓝[>] 0, (k : ℝ) * (C : ℝ)^t < 1 := by
    refine (hc.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually (gt_mem_nhds ?_)
    simpa using (show (k : ℝ) < 1 by exact_mod_cast hk)
  obtain ⟨θ,hk',hθ,hθ'⟩ := (hl.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0:ℝ) 1 from
    Ioo_mem_nhdsGT zero_lt_one)).exists
  let a := (1-θ) * (2:ℝ)⁻¹ + θ * (4:ℝ)⁻¹
  have ha : 0 < a := by unfold a; linarith
  have ha' : a < (2:ℝ)⁻¹ := by unfold a; linarith
  have hb : (2:ℝ)⁻¹ < 1-a := by linarith
  have he : ENNReal.ofReal a + ENNReal.ofReal (1-a) = 1 := by
    rw [← ENNReal.ofReal_add ha.le (by linarith),add_sub_cancel,ENNReal.ofReal_one]
  refine ⟨θ,(ENNReal.ofReal a)⁻¹,(ENNReal.ofReal (1-a))⁻¹,⟨hθ,hθ'⟩,?_,
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ha).ne',?_,
    ENNReal.HolderConjugate.inv_inv he,?_,?_⟩
  · rw [← ENNReal.inv_lt_inv,inv_inv]
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 2⁻¹)).mpr ha'
  · rw [← ENNReal.inv_lt_inv,inv_inv]
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < 1-a)).mpr hb
  · rw [inv_inv]
    unfold a
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by linarith),
      ENNReal.ofReal_mul hθ.le,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 4)]
    norm_num
  · rw [← NNReal.coe_lt_coe,NNReal.coe_mul,NNReal.coe_rpow,NNReal.coe_one]
    exact hk'

end LeanLibrary.Beltrami
