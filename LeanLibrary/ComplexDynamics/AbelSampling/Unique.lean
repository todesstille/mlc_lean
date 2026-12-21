module

public import LeanLibrary.ComplexDynamics.AbelSampling.Blaschke

/-! Bounded half-plane functions are determined by their positive integer samples. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AbelSampling

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

variable {f g : ℂ → ℂ} {z w c : ℂ} {x r R B : ℝ} {n N : ℕ}

/-- For 1 < t < 2 the zero at n+2 costs at most (n+1)/(n+2). -/
theorem node_real (n : ℕ) (hx : x ∈ Ioo (1:ℝ) 2) :
    ‖node (n+2) x‖ ≤ (n+1 : ℝ)/(n+2) := by
  obtain ⟨hl,hu⟩ := hx
  have hn := Nat.cast_nonneg (α := ℝ) n
  rw [node,norm_div,← ofReal_sub,← ofReal_add,norm_real,norm_real,
    Real.norm_of_nonpos (by linarith),Real.norm_of_nonneg (by linarith),
    div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem finite_samples (hf : AnalyticOnNhd ℂ f right) (hb : ∀ t ∈ right, ‖f t‖ ≤ B)
    (hx : x ∈ Ioo (1:ℝ) 2)
    (hz : ∀ k : ℕ, k < n → f (k+2) = 0) : ‖f x‖ ≤ B / (n+1) := by
  have hp : (x:ℂ) ∈ right := show 0 < (x:ℂ).re by rw [ofReal_re];linarith [hx.1]
  induction n generalizing f with
  | zero => simpa using hb _ hp
  | succ n ih =>
    let a : ℝ := n+2
    have ha : 0 < a := by unfold a;positivity
    have he : f a = 0 := by unfold a;push_cast;exact hz n (Nat.lt_succ_self _)
    have hh := remove_analytic ha hf
    have hk := remove_bound ha hf hb he
    have ht (k : ℕ) (hkn : k < n) : remove f a (k+2) = 0 := by
      have hn : (k:ℂ) + 2 ≠ (a:ℂ) := by
        unfold a
        push_cast
        exact ne_of_apply_ne Complex.re (by simp;exact hkn.ne)
      rw [remove,dslope_of_ne _ hn,slope_def_field,hz k (Nat.lt_succ_of_lt hkn),he]
      simp
    rw [← remove_identity ha hp he,norm_mul,Nat.cast_succ,add_assoc,one_add_one_eq_two]
    have h₀ := (norm_nonneg _).trans (hb _ hp)
    refine (mul_le_mul (ih hh hk ht) (node_real n hx)
      (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp

theorem right_connected : IsPreconnected right := by
  suffices Convex ℝ right from this.isPreconnected
  intro z hz w hw a b ha hb he
  change 0 < z.re at hz
  change 0 < w.re at hw
  change 0 < (a • z + b • w).re
  rw [add_re,smul_re,smul_re]
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with h|h
  · rw [← h,zero_add] at he
    rw [← h,he]
    simpa
  · exact add_pos_of_pos_of_nonneg (mul_pos h hz) (mul_nonneg hb hw.le)

theorem sample_zero (hf : AnalyticOnNhd ℂ f right) (hb : ∀ t ∈ right, ‖f t‖ ≤ B)
    (hz : ∀ n : ℕ, f (n+2) = 0) : ∀ z ∈ right, f z = 0 := by
  have hh (t) (ht : t ∈ Ioo (1:ℝ) 2) : f t = 0 := by
    by_contra hn
    obtain ⟨n,hk⟩ := exists_nat_gt (B / ‖f t‖)
    rw [div_lt_iff₀ (norm_pos_iff.mpr hn)] at hk
    have hu := finite_samples (n := n) hf hb ht (fun k _ => hz k)
    rw [le_div_iff₀ (by positivity)] at hu
    linarith [norm_pos_iff.mpr hn]
  have h₀ : (1:ℂ) ∈ right := by simp [right]
  have hm : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 1) (𝓝[≠] (1:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [ofReal_one] using
        (continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi (1:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact show (t:ℂ) ≠ 1 by simpa using (show 1 < t from ht).ne'
  apply fun z hz => (hf.eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_const (v := (0:ℂ))) right_connected h₀ ?_) hz
  apply hm.frequently
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (1:ℝ) < 2))).mono hh).frequently

end LeanLibrary.AbelSampling
