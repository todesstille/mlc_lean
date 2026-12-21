module

public import LeanLibrary.ComplexDynamics.SampleContinuation.Residual

/-! Uniform interpolation on a parameter domain from accumulating samples. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SampleContinuation

open Complex Function Set Filter Metric Topology
variable {F : ℂ → ℂ → ℂ} {f : ℂ → ℂ} {S V : Set ℂ}
variable {p x z w : ℂ} {M r : ℝ}

def tested (F : ℂ → ℂ → ℂ) (S : Set ℂ) (w : ℂ) :=
  AnalyticOnNhd ℂ (fun p => F p w) S

theorem next_tests (h : ∃ᶠ u in 𝓝[≠] z, tested F S u)
    (hw : tested F S w) (hn : w ≠ z) (x : ℂ) :
    ∃ᶠ u in 𝓝[≠] z, tested (fun p => residual (F p) w x) S u := by
  apply (h.and_eventually ((eventually_ne_nhds hn.symm).filter_mono nhdsWithin_le_nhds)).mono
  rintro u ⟨hu,he⟩ p hp
  simp only [residual,dslope_of_ne _ he,slope_def_field]
  exact analyticAt_const.fun_mul (((hu p hp).fun_sub (hw p hp)).fun_div analyticAt_const
    (sub_ne_zero.mpr he))

theorem approximate (hr : 0 < r) (hx : x ∈ ball z (r/16)) (hM : 0 ≤ M)
    (hf : ∀ p ∈ S, AnalyticOnNhd ℂ (F p) (closedBall z r))
    (hb : ∀ p ∈ S, ∀ u ∈ closedBall z r, ‖F p u‖ ≤ M)
    (h : ∃ᶠ u in 𝓝[≠] z, tested F S u) (n : ℕ) :
    ∃ f, AnalyticOnNhd ℂ f S ∧ ∀ p ∈ S, ‖F p x - f p‖ ≤ M * (1/2)^n := by
  induction n generalizing F M with
  | zero =>
    refine ⟨fun _ => 0,analyticOnNhd_const,fun p hp => ?_⟩
    simpa using hb p hp x (mem_closedBall.mpr (by linarith [mem_ball.mp hx]))
  | succ n ih =>
    obtain ⟨w,⟨hw,hn⟩,ht⟩ := frequently_iff.mp h
      (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z (by positivity : 0 < r/16)))
        self_mem_nhdsWithin)
    obtain ⟨g,hg,he⟩ := ih (div_nonneg hM (by norm_num : (0:ℝ) ≤ 2)) (fun p hp => residual_analytic (hf p hp) w x)
      (fun p hp => residual_bound hr hM (hf p hp) (hb p hp) hw hx) (next_tests h ht hn x)
    refine ⟨fun p => F p w + g p,fun p hp => (ht p hp).fun_add (hg p hp),fun p hp => ?_⟩
    have hh := he p hp
    rw [residual_value] at hh
    rw [← sub_sub,pow_succ]
    convert hh using 1
    ring

theorem around (ho : IsOpen S) (hr : 0 < r) (hM : 0 ≤ M)
    (hf : ∀ p ∈ S, AnalyticOnNhd ℂ (F p) (closedBall z r))
    (hb : ∀ p ∈ S, ∀ u ∈ closedBall z r, ‖F p u‖ ≤ M)
    (h : ∃ᶠ u in 𝓝[≠] z, tested F S u) (hx : x ∈ ball z (r/16)) : tested F S x := by
  choose g hg he using approximate hr hx hM hf hb h
  have ht : Tendsto (fun n : ℕ => M * (1/2)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul M
  have hl : TendstoLocallyUniformlyOn g (fun p => F p x) atTop S := by
    refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε _ _ => ⟨S,self_mem_nhdsWithin,?_⟩
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn p hp
    rw [dist_eq_norm]
    exact (he n p hp).trans_lt hn
  exact (hl.differentiableOn (Eventually.of_forall fun n => (hg n).differentiableOn) ho).analyticOnNhd ho

end LeanLibrary.SampleContinuation
