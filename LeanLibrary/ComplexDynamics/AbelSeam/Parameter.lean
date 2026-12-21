module

public import LeanLibrary.ComplexDynamics.AbelSeam.Limit

/-! Holomorphic dependence of the vertical transform and the inverse Abel coordinate. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AbelSeam

open Complex Function Set Filter Metric Topology MeasureTheory
open LeanLibrary.LogarithmicRotation

variable {z w : ℂ} {a b t B M : ℝ} {g f : ℂ → ℂ}

variable {U : Set ℂ} {p : ℂ} {F : ℂ → ℂ → ℂ} {ε ρ : ℝ}

/-- Each complex disk in the parameter space can be treated separately. -/
structure Family (F : ℂ → ℂ → ℂ) (U : Set ℂ) (M : ℝ) : Prop where
  planar : ∀ p ∈ U, Data (F p) M
  parameter : ∀ z ∈ seam, AnalyticOnNhd ℂ (fun p => F p z) U

theorem Family.vertical_analytic (h : Family F U M) (ha : |a| ≤ 1/4) (t : ℝ) :
    AnalyticOnNhd ℂ (fun p => F p (vertical a t)) U :=
  h.parameter _ (closed_sub (by simpa [closedSeam] using ha))

private theorem variation_measurable {A D : ℂ → ℝ → ℂ} (hu : U ∈ 𝓝 p)
    (hc : ∀ q ∈ U, Continuous (A q)) (hd : ∀ t, HasDerivAt (fun q => A q t) (D p t) p) :
    AEStronglyMeasurable (D p) volume := by
  classical
  let S := fun q t => if q ∈ U then (A q t - A p t)/(q-p) else (0:ℂ)
  have hc' (q : ℂ) : Continuous (S q) := by
    by_cases hq : q ∈ U
    · simp only [S,ite_eq_left hq]
      exact ((hc q hq).sub (hc p (mem_of_mem_nhds hu))).div_const _
    · simp only [S,ite_eq_right hq]
      exact continuous_const
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] p) (fun q => (hc' q).aestronglyMeasurable)
    (ae_of_all _ fun t => (hasDerivAt_iff_tendsto_slope.mp (hd t)).congr' ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hu] with q hq
  simp only [slope_def_field,S,ite_eq_left hq]

theorem Family.transform_analytic (h : Family F U M) (ho : IsOpen U)
    (ha : |a| ≤ 1/4) (hz : z ∈ pane a) :
    AnalyticOnNhd ℂ (fun p => transform a (F p) z) U := by
  refine DifferentiableOn.analyticOnNhd (fun p hp => ?_) ho
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hp)
  let A := fun q t => F q (vertical a t) * diffKernel z (vertical a t)
  let D := fun q t => deriv (fun v => F v (vertical a t)) q * diffKernel z (vertical a t)
  have hc (q : ℂ) (hq : q ∈ U) : Continuous (A q) :=
    ((h.planar q hq).line ha).mul (diffKernel_continuous ha hz)
  have hd (q : ℂ) (hq : q ∈ U) (t : ℝ) : HasDerivAt (fun v => A v t) (D q t) q :=
    (h.vertical_analytic ha t _ hq).differentiableAt.hasDerivAt.mul_const _
  have hr' : 0 < r/2 := by positivity
  have hb (t : ℝ) (q : ℂ) (hq : q ∈ ball p (r/2)) :
      ‖D q t‖ ≤ (M/(r/2))*‖diffKernel z (vertical a t)‖ := by
    have hs : closedBall q (r/2) ⊆ U := by
      intro v hv
      apply hu
      exact (dist_triangle v q p).trans_lt (by linarith [mem_ball.mp hq,mem_closedBall.mp hv])
    rw [show D q t = _ * _ from rfl,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr'
    · apply DifferentiableOn.diffContOnCl
      exact (h.vertical_analytic ha t).differentiableOn.mono (closure_ball_subset_closedBall.trans hs)
    exact fun v hv => (h.planar v (hs (sphere_subset_closedBall hv))).on_line ha t
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := A) (F' := D)
    (ball_mem_nhds p hr') (eventually_of_mem (ho.mem_nhds hp) fun q hq => (hc q hq).aestronglyMeasurable)
    ((h.planar p hp).integrable ha hz) (variation_measurable (ho.mem_nhds hp) hc (hd p hp))
    (ae_of_all _ hb) ((diffKernel_integrable ha hz).norm.const_mul (M/(r/2)))
    (ae_of_all _ fun t q hq => hd q (hu (ball_subset_ball (by linarith : r/2 ≤ r) hq)) t)
  exact hi.2.differentiableAt.differentiableWithinAt

theorem Family.center_analytic (h : Family F U M) (ho : IsOpen U) (hz : z ∈ middle) :
    AnalyticOnNhd ℂ (fun p => center (F p) z) U :=
  fun _ hp => (h.transform_analytic ho (select_pane hz).1 (select_pane hz).2 _ hp).div
    analyticAt_const jump_ne

theorem Family.solve_analytic (h : Family F U M) (ho : IsOpen U) (hz : z ∈ strip) :
    AnalyticOnNhd ℂ (fun p => solve (F p) z) U := by
  intro p hp
  rcases strip_cases hz with hm|⟨hs,hp'⟩|⟨hs,hp'⟩
  · exact (h.center_analytic ho hm p hp).congr (eventually_of_mem (ho.mem_nhds hp)
      fun q hq => ((h.planar q hq).solve_middle hm).symm)
  · exact ((h.center_analytic ho hp' p hp).sub (h.parameter _ hs p hp)).congr
      (eventually_of_mem (ho.mem_nhds hp) fun q hq => ((h.planar q hq).solve_left hs hp').symm)
  · exact ((h.center_analytic ho hp' p hp).add (h.parameter _ hs p hp)).congr
      (eventually_of_mem (ho.mem_nhds hp) fun q hq => ((h.planar q hq).solve_right hs hp').symm)

variable {r : ℂ → ℂ}

structure SmallFamily (F : ℂ → ℂ → ℂ) (r : ℂ → ℂ) (U : Set ℂ) (ε ρ : ℝ) : Prop where
  small : ∀ p ∈ U, Small (F p) (r p) ε ρ
  base : AnalyticOnNhd ℂ r U
  along : ∀ p ∈ U, ∀ z ∈ seam, ∀ y : ℂ → ℂ, AnalyticAt ℂ y p →
    y p ∈ closedBall (r p+z) (ρ*weight z) → AnalyticAt ℂ (fun q => F q (y q)) p

theorem SmallFamily.picard_analytic (h : SmallFamily F r U ε ρ) (ho : IsOpen U)
    (n : ℕ) (hz : z ∈ strip) : AnalyticOnNhd ℂ (fun p => picard (F p) (r p) n z) U := by
  induction n generalizing z with
  | zero => exact fun _ _ => analyticAt_const
  | succ n ih =>
    have hd : Family (fun p => F p ∘ chart (r p) (picard (F p) (r p) n)) U ε := by
      refine ⟨fun p hp => (h.small p hp).data ((h.small p hp).iterates n),?_⟩
      intro w hw p hp
      have hm := (seam_strip hw).1
      exact h.along p hp w hw (fun q => chart (r q) (picard (F q) (r q) n) w)
        (((h.base p hp).add analyticAt_const).add (ih hm p hp)) (((h.small p hp).iterates n).mem _ hm)
    exact hd.solve_analytic ho hz

theorem SmallFamily.limit_analytic (h : SmallFamily F r U ε ρ) (ho : IsOpen U) (hz : z ∈ strip) :
    AnalyticOnNhd ℂ (fun p => limit (F p) (r p) z) U := by
  have ht : TendstoLocallyUniformlyOn (fun n p => picard (F p) (r p) n z)
      (fun p => limit (F p) (r p) z) atTop U := by
    refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun δ hd p _ =>
      ⟨U,self_mem_nhdsWithin,?_⟩
    filter_upwards [tail_small (weight z) hd] with n hn
    intro q hq
    rw [dist_comm]
    exact ((h.small q hq).tail hz n).trans_lt hn
  exact (ht.differentiableOn (Eventually.of_forall fun n =>
    (h.picard_analytic ho n hz).differentiableOn) ho).analyticOnNhd ho

theorem SmallFamily.inverseAbel_analytic (h : SmallFamily F r U ε ρ) (ho : IsOpen U)
    (hz : z ∈ strip) : AnalyticOnNhd ℂ (fun p => inverseAbel (F p) (r p) z) U :=
  fun p hp => ((h.base p hp).add analyticAt_const).add (h.limit_analytic ho hz p hp)

end LeanLibrary.AbelSeam
