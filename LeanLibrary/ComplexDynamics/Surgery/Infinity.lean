module

public import LeanLibrary.ComplexDynamics.Surgery.Factorization
import TauCeti.Analysis.Complex.Liouville

/-! Exact degree and leading coefficient after a principal change of coordinates. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Surgery

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity
open scoped ComplexConjugate Polynomial

variable {g f μ a b u v : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

open Polynomial Asymptotics
variable {d : ℕ} {L : ℂ}

def Leading (f : ℂ → ℂ) (d : ℕ) (L : ℂ) : Prop :=
  Tendsto (fun z => f z / z^d) (cobounded ℂ) (𝓝 L)

theorem Leading.polynomial (h : Leading f d L) (hf : Differentiable ℂ f)
    (hd : 0 < d) (hL : L ≠ 0) :
    ∃ P : ℂ[X], P.natDegree = d ∧ P.leadingCoeff = L ∧ f = fun z => P.eval z := by
  obtain _|n := d
  · omega
  let G (z : ℂ) := f z - L * z^(n+1)
  have he : Differentiable ℂ G := hf.sub ((differentiable_const L).mul (differentiable_id.pow _))
  have ho : G =o[cobounded ℂ] (fun z => z^(n+1)) := by
    refine isLittleO_of_tendsto' ((eventually_ne_cobounded (0:ℂ)).mono
      fun _ hz h0 => False.elim (pow_ne_zero _ hz h0)) ?_
    have ht := (show Tendsto _ _ _ from h).sub_const L
    rw [sub_self] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ne_cobounded (0:ℂ)] with z hz
    simp only [G,sub_div,mul_div_cancel_right₀ _ (pow_ne_zero _ hz)]
  obtain ⟨Q,hQ,hq⟩ := he.exists_eq_polynomial_eval_of_isLittleO_pow ho
  have hn := natDegree_C_mul_X_pow (n+1) L hL
  have hl : Q.natDegree < (C L * X^(n+1)).natDegree := by omega
  refine ⟨C L * X^(n+1) + Q,(natDegree_add_eq_left_of_natDegree_lt hl).trans hn,
    (leadingCoeff_add_of_degree_lt' (degree_lt_degree hl)).trans (leadingCoeff_C_mul_X_pow _ _),?_⟩
  funext z
  have heq : G z = Q.eval z := congrFun hq z
  simp [← heq,G]

theorem homeo_infinity (H : ℂ ≃ₜ ℂ) : Tendsto H (cobounded ℂ) (cobounded ℂ) := by
  rw [cobounded_eq_cocompact]
  exact (isProperMap_iff_tendsto_cocompact.mp H.isProperMap).2

theorem normalized_inverse (h : Tendsto (fun z => H z - z) (cobounded ℂ) (𝓝 0)) :
    Tendsto (fun z => H.symm z / z) (cobounded ℂ) (𝓝 1) := by
  have ht := (((h.comp (homeo_infinity H.symm)).neg.mul tendsto_inv₀_cobounded).add_const 1)
  rw [neg_zero,zero_mul,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ne_cobounded (0:ℂ)] with z hz
  simp only [comp_apply,Homeomorph.apply_symm_apply]
  field_simp
  ring

theorem Leading.conjugate (h : Leading g d L) (hd : 0 < d)
    (ht : Tendsto (fun z => H z - z) (cobounded ℂ) (𝓝 0)) :
    Leading (H ∘ g ∘ H.symm) d L := by
  have hg := (show Tendsto _ _ _ from h).comp (homeo_infinity H.symm)
  have h₀ := hg.mul ((normalized_inverse ht).pow d)
  rw [one_pow,mul_one] at h₀
  have h₁ : Leading (g ∘ H.symm) d L := by
    apply h₀.congr'
    filter_upwards [(homeo_infinity H.symm).eventually (eventually_ne_cobounded (0:ℂ))] with z hz
    simp only [comp_apply,div_pow,← mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hz)]
  obtain ⟨B,hB⟩ := displacement_bound H.continuous ht
  have he : Tendsto (fun z => (H (g (H.symm z)) - g (H.symm z)) / z^d) (cobounded ℂ) (𝓝 0) := by
    have hu := ((tendsto_inv₀_cobounded (α:=ℂ)).pow d).norm.const_mul B
    rw [zero_pow hd.ne',norm_zero,mul_zero] at hu
    refine squeeze_zero_norm (fun z => ?_) hu
    simp only [div_eq_mul_inv,norm_mul,inv_pow]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  have hl := he.add (show Tendsto _ _ _ from h₁)
  rw [zero_add] at hl
  exact hl.congr' (.of_forall fun z => by simp [sub_div])

end LeanLibrary.Surgery
