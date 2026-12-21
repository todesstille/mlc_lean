module

public import LeanLibrary.ComplexDynamics.KoenigsGerms.Contraction

/-! KoenigsGerms — Attracting. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.KoenigsGerms

open Complex Function Set Filter Metric Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.StraightenedOrbits
variable {f g h u v : ℂ → ℂ} {x y z a b : ℂ} {r t R : ℝ} {n : ℕ}

/-- Analytic solution of the additive cohomological equation near
an attracting point. No global domain of iteration is required. -/
theorem sum_error (hg : AnalyticAt ℂ g x) (hx : g x = x) (ha : ‖deriv g x‖ < 1)
    (hh : AnalyticAt ℂ h x) (hz : h x = 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u x ∧ u x = 0 ∧
      ∀ᶠ z in 𝓝 x, u z = h z + u (g z) := by
  obtain ⟨r,t,B,hr,ht,ht',hb,hb'⟩ := neighborhood hg hx ha hh hz
  let F (n : ℕ) (z : ℂ) := h (g^[n] z)
  have hc := fun z (hz' : z ∈ ball x r) => orbit_control ht ht'
    (fun w hw => ⟨(hb' w hw).1,(hb' w hw).2.2.1⟩) hz'
  have hu : Summable (fun n : ℕ => B*(t^n*r)) :=
    ((summable_geometric_of_lt_one ht.le ht').mul_right r).mul_left B
  have he (n : ℕ) (z : ℂ) (hz' : z ∈ ball x r) : ‖F n z‖ ≤ B*(t^n*r) :=
    ((hb' _ (hc _ hz' n).1).2.2.2).trans
      (mul_le_mul_of_nonneg_left (hc _ hz' n).2.2.le hb.le)
  have hf (n : ℕ) : DifferentiableOn ℂ (F n) (ball x r) :=
    fun z hz' => (((hb' _ (hc _ hz' n).1).2.1.comp (hc _ hz' n).2.1).differentiableAt).differentiableWithinAt
  refine ⟨fun z => ∑' n, F n z, (Complex.differentiableOn_tsum_of_summable_norm
      hu hf isOpen_ball he).analyticAt (ball_mem_nhds _ hr),?_,?_⟩
  · have hs (n : ℕ) : F n x = 0 := by
      unfold F
      rw [((show IsFixedPt g x from hx).iterate n).eq,hz]
    simp [hs]
  · filter_upwards [ball_mem_nhds x hr] with z hz'
    have hsum : Summable (fun n => F n z) := hu.of_norm_bounded fun n => he n z hz'
    rw [hsum.tsum_eq_zero_add]
    simp only [F,iterate_zero_apply,iterate_succ_apply]

theorem attracting (hg : AnalyticAt ℂ g x) (hx : g x = x) (ha : ‖deriv g x‖ < 1)
    (hn : deriv g x ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u x ∧ u x = 0 ∧ deriv u x = 1 ∧
      ∀ᶠ z in 𝓝 x, u (g z) = deriv g x * u z := by
  let w (z : ℂ) := dslope g x z / deriv g x
  have hw : w x = 1 := by simp [w,dslope_same,div_self hn]
  have hw' : AnalyticAt ℂ w x := (hg.dslope x).div analyticAt_const hn
  obtain ⟨u,hu,hu',hs⟩ := sum_error hg hx ha
    (hw'.clog (by rw [hw]; exact Complex.one_mem_slitPlane)) (by simp [hw])
  refine ⟨fun z => (z-x)*Complex.exp (u z),
    (analyticAt_id.sub analyticAt_const).mul hu.cexp,by simp,?_,?_⟩
  · have hd := ((hasDerivAt_id' x).sub_const x).mul hu.differentiableAt.hasDerivAt.cexp
    simpa [hu'] using! hd.deriv
  · filter_upwards [hs,hw'.continuousAt.eventually_ne (show w x ≠ 0 by simp [hw])] with z hz hn'
    have he := sub_smul_dslope g x z
    rw [smul_eq_mul,hx] at he
    rw [hz,Complex.exp_add,Complex.exp_log hn',← he]
    unfold w
    field_simp

end LeanLibrary.KoenigsGerms
