module

public import LeanLibrary.ComplexDynamics.AnalyticMotion.Uniform

/-! Uniform chord control, including divided differences at a critical value. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AnalyticMotion

open Complex Function Set Filter Metric Topology

variable {F G : ℕ → ℂ → ℂ} {f g : ℂ → ℂ} {x y z c : ℂ} {S K : Set ℂ}
variable {r ε : ℝ} {P : ℕ → ℂ → Prop}

theorem Moves.chords (h : Moves F f x) (he : 0 < ε) :
    ∃ r > 0, ∀ᶠ n in atTop, ∀ z ∈ ball x r, ∀ y ∈ ball x r,
      ‖F n y - F n z - deriv f x * (y-z)‖ ≤ ε*‖y-z‖ := by
  have ht := Metric.tendsto_nhds.mp h.derivative.limit ε he
  obtain ⟨S,ho,hx,hs⟩ := unpack (P := fun n y => AnalyticAt ℂ (F n) y ∧
      dist (deriv (F n) y) (deriv f x) < ε) (h.regular.and ht)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  refine ⟨r,hr,?_⟩
  filter_upwards [hs] with n hn z hz y hy
  let G (w : ℂ) := F n w - deriv f x * w
  have hd (w : ℂ) (hw : w ∈ ball x r) :
      HasDerivAt G (deriv (F n) w - deriv f x) w := by
    have hc := (hn w (hb hw)).1.differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id' w).const_mul (deriv f x))
    rw [mul_one] at hc
    exact hc
  have hl := (convex_ball x r).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (hd w hw).differentiableAt) (C := ε)
    (fun w hw => by rw [(hd w hw).deriv,← dist_eq_norm];exact (hn w (hb hw)).2.le) hz hy
  rw [show G y - G z = F n y - F n z - deriv f x * (y-z) by unfold G;ring] at hl
  exact hl

theorem Moves.local_inj (h : Moves F f x) (hd : deriv f x ≠ 0) :
    ∃ r > 0, ∀ᶠ n in atTop, InjOn (F n) (ball x r) := by
  have hn := norm_pos_iff.mpr hd
  obtain ⟨r,hr,hb⟩ := h.chords (by positivity : 0 < ‖deriv f x‖ / 2)
  refine ⟨r,hr,?_⟩
  filter_upwards [hb] with n ht y hy z hz he
  by_contra hne
  have hl := ht z hz y hy
  rw [he,sub_self,zero_sub,norm_neg,norm_mul] at hl
  linarith [mul_pos hn (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]

theorem inj_compact (hk : IsCompact K) (h : ∀ x ∈ K, Moves F f x)
    (hi : InjOn f K) (hd : ∀ x ∈ K, deriv f x ≠ 0) :
    ∀ᶠ n in atTop, InjOn (F n) K := by
  by_contra hn
  obtain ⟨s,hs,hb⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  unfold InjOn at hb
  push Not at hb
  choose v hv w hw he hne using hb
  obtain ⟨x,hx,t,ht,hv'⟩ := hk.tendsto_subseq hv
  obtain ⟨y,hy,u,hu,hw'⟩ := hk.tendsto_subseq (x := w ∘ t) (fun _ => hw _)
  have hl := (hs.comp (ht.comp hu)).tendsto_atTop
  have hr := hv'.comp hu.tendsto_atTop
  have eq : f x = f y := tendsto_nhds_unique
    (((h x hx).limit.eval hl hr).congr (fun i => he (t (u i)))) ((h y hy).limit.eval hl hw')
  obtain rfl := hi hx hy eq
  obtain ⟨r,hr',hh⟩ := (h x hx).local_inj (hd _ hx)
  obtain ⟨i,hi',hv'',hw''⟩ := ((hl.eventually hh).and
    ((hr.eventually (ball_mem_nhds x hr')).and (hw'.eventually (ball_mem_nhds x hr')))).exists
  exact hne _ (hi' hv'' hw'' (he _))

theorem Moves.diagonal (h : Moves F f x) :
    Joint (fun n => dslope (F n) x) x (dslope f x x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨r,hr,hb⟩ := h.chords (half_pos he)
  have hc := (h.derivative.limit.eval tendsto_id tendsto_const_nhds)
  filter_upwards [index_limit.eventually hb,
    point_limit.eventually (show ∀ᶠ z in 𝓝 x, z ∈ ball x r from ball_mem_nhds x hr),
    index_limit.eventually (Metric.tendsto_nhds.mp hc ε he)] with q hn hz hd
  rw [dslope_same]
  by_cases hh : q.2 = x
  · rw [hh,dslope_same]; exact hd
  have ht := hn _ (mem_ball_self hr) _ hz
  rw [← sub_smul_dslope,smul_eq_mul,mul_comm (deriv f x),← mul_sub,norm_mul,mul_comm (ε/2)] at ht
  rw [dist_eq_norm]
  exact (le_of_mul_le_mul_left ht (norm_pos_iff.mpr (sub_ne_zero.mpr hh))).trans_lt (half_lt_self he)

theorem Moves.divided (h : Moves F f x) : Moves (fun n => dslope (F n) x) (dslope f x) x := by
  refine ⟨h.analytic.dslope _,h.regular.mono (fun _ ha => ha.dslope _),?_⟩
  filter_upwards [h.limits] with y hy
  by_cases he : y = x
  · subst y;exact h.diagonal
  have hp := (show Tendsto _ _ _ from hy).sub
    (h.limit.eval index_limit (tendsto_const_nhds (x := x)))
  have ht := hp.div ((point_limit (x := y)).sub_const x) (sub_ne_zero.mpr he)
  rw [dslope_of_ne _ he,slope_def_field]
  apply ht.congr'
  filter_upwards [point_limit.eventually (eventually_ne_nhds he)] with q hq
  rw [dslope_of_ne _ hq,slope_def_field]
  rfl

end LeanLibrary.AnalyticMotion
