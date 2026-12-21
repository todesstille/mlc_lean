module

public import LeanLibrary.ComplexDynamics.StraightenedOrbits.Result

/-! Koenigs coordinates from the summable logarithm of the derivative ratio. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.KoenigsGerms

open Complex Function Set Filter Metric Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.StraightenedOrbits
variable {f g h u v : ℂ → ℂ} {x y z a b : ℂ} {r t R : ℝ} {n : ℕ}

/-- Local estimates on a contraction and an arbitrary analytic error
vanishing at the fixed point. -/
theorem neighborhood (hg : AnalyticAt ℂ g x) (hx : g x = x) (ha : ‖deriv g x‖ < 1)
    (hh : AnalyticAt ℂ h x) (hz : h x = 0) :
    ∃ r t B : ℝ, 0 < r ∧ 0 < t ∧ t < 1 ∧ 0 < B ∧
      ∀ z ∈ ball x r, AnalyticAt ℂ g z ∧ AnalyticAt ℂ h z ∧
        dist (g z) x ≤ t * dist z x ∧ ‖h z‖ ≤ B * dist z x := by
  obtain ⟨t,ht,ht'⟩ := exists_between ha
  let B := ‖deriv h x‖ + 1
  have hb : ‖deriv h x‖ < B := by unfold B; linarith
  have h₁ := ((hg.dslope x).continuousAt.norm.eventually
    (gt_mem_nhds (show ‖dslope g x x‖ < t by rwa [dslope_same])))
  have h₂ := ((hh.dslope x).continuousAt.norm.eventually
    (gt_mem_nhds (show ‖dslope h x x‖ < B by rwa [dslope_same])))
  obtain ⟨r,hr,hb'⟩ := Metric.eventually_nhds_iff.mp
    (hg.eventually_analyticAt.and (hh.eventually_analyticAt.and (h₁.and h₂)))
  refine ⟨r,t,B,hr,(norm_nonneg _).trans_lt ht,ht',(norm_nonneg _).trans_lt hb,fun z hz' => ?_⟩
  obtain ⟨hg',hh',ha',hb''⟩ := hb' (mem_ball.mp hz')
  refine ⟨hg',hh',?_,?_⟩
  · have he := sub_smul_dslope g x z
    rw [smul_eq_mul,hx] at he
    rw [dist_eq_norm,← he,norm_mul,mul_comm,dist_eq_norm]
    exact mul_le_mul_of_nonneg_right ha'.le (norm_nonneg _)
  · have he := sub_smul_dslope h x z
    rw [smul_eq_mul,hz,sub_zero] at he
    rw [← he,norm_mul,mul_comm,dist_eq_norm]
    exact mul_le_mul_of_nonneg_right hb''.le (norm_nonneg _)

theorem orbit_control (ht : 0 < t) (ht' : t < 1)
    (hg : ∀ w ∈ ball x r, AnalyticAt ℂ g w ∧ dist (g w) x ≤ t * dist w x)
    (hz : z ∈ ball x r) (n : ℕ) :
    g^[n] z ∈ ball x r ∧ AnalyticAt ℂ g^[n] z ∧ dist (g^[n] z) x < t^n*r := by
  induction n with
  | zero => exact ⟨hz,analyticAt_id,by simpa using mem_ball.mp hz⟩
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := hg _ ih.1
    rw [iterate_succ']
    refine ⟨mem_ball.mpr (h₂.trans_lt ?_),h₁.comp ih.2.1,h₂.trans_lt ?_⟩
    · exact (mul_le_of_le_one_left dist_nonneg ht'.le).trans_lt (mem_ball.mp ih.1)
    · rw [pow_succ',mul_assoc]
      exact mul_lt_mul_of_pos_left ih.2.2 ht

end LeanLibrary.KoenigsGerms
