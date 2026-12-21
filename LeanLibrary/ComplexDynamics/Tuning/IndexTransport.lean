module

public import LeanLibrary.ComplexDynamics.Tuning.LocalDegree
public import LeanLibrary.ComplexDynamics.Tuning.CommonExterior

/-! Positive local degree for a holomorphic graph crossing a moving
point, and its invariance under the coordinate changes used at exit. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology
open LeanLibrary.LogSeparation LeanLibrary.WindowLogarithm
open LeanLibrary.DynamicalRays
open scoped Topology

namespace LocalDegree

variable {f g l : ℂ → ℂ} {a c x y z : ℂ} {r s : ℝ} {n : ℕ} {S : Set ℂ}

theorem Positive.transfer (h : Positive f c) (hl : ∀ᶠ z in 𝓝[≠] c,
    ContinuousAt l z ∧ g z = exp (l z) * f z) : Positive g c := by
  obtain ⟨r,hr,n,hn,u,hu,he⟩ := h
  obtain ⟨s,hs,hb⟩ := Metric.eventually_nhds_iff_ball.mp
    ((eventually_nhdsWithin_iff.mp hl).and (ball_mem_nhds c hr))
  have hi : ball c s \ {c} ⊆ ball c r \ {c} := fun _ hz => ⟨(hb _ hz.1).2,hz.2⟩
  have hc : ContinuousOn l (ball c s \ {c}) :=
    continuousOn_of_forall_continuousAt fun _ hz => ((hb _ hz.1).1 hz.2).1
  refine ⟨s,hs,n,hn,_,hc.add (hu.mono hi),?_⟩
  intro z hz
  simp only [Pi.add_apply,((hb _ hz.1).1 hz.2).2,he _ (hi hz),exp_add,mul_assoc]

theorem Positive.congr (h : Positive f c) (he : f =ᶠ[𝓝 c] g) : Positive g c := by
  refine h.transfer (l:=fun _ => 0) ?_
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with z hz
  exact ⟨continuousAt_const,by simpa using hz.symm⟩

theorem analytic_positive (hf : AnalyticAt ℂ f c)
    (hz : f c = 0) (hn : ¬ ∀ᶠ t in 𝓝 c, f t = 0) : Positive f c := by
  obtain ⟨n,g,hg,hne,he⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  have hp : 0 < n := by
    by_contra! h
    have hh := he.self_of_nhds
    rw [hz,Nat.eq_zero_of_le_zero h,pow_zero,one_smul] at hh
    exact hne hh.symm
  obtain ⟨r,hr,hi⟩ := Metric.eventually_nhds_iff_ball.mp
    (he.and (hg.eventually_analyticAt.and (hg.continuousAt.tendsto.eventually_ne hne)))
  obtain ⟨l,hl,hl'⟩ := ball_log (f:=g) hr
    (continuousOn_of_forall_continuousAt fun z hz => (hi z hz).2.1.continuousAt)
    (fun z hz => (hi z hz).2.2)
  exact ⟨r,hr,n,hp,l,hl.mono sdiff_subset,fun z hz => by
    rw [(hi z hz.1).1,smul_eq_mul,hl' _ hz.1,mul_comm]⟩

/-- A noncritical analytic change of target preserves the sign in
both directions. Only the path through the target needs to be continuous. -/
theorem analytic_change (hg : AnalyticAt ℂ g (f c)) (hn : deriv g (f c) ≠ 0)
    (hf : ∀ᶠ z in 𝓝 c, ContinuousAt f z) :
    Positive (fun z => g (f z) - g (f c)) c ↔ Positive (fun z => f z - f c) c := by
  have ha := hg.dslope (f c)
  have he : dslope g (f c) (f c) ≠ 0 := by rwa [dslope_same]
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff_ball.mp
    (ha.eventually_analyticAt.and (ha.continuousAt.tendsto.eventually_ne he))
  obtain ⟨l,hl,hl'⟩ := ball_log (f:=dslope g (f c)) hr
    (continuousOn_of_forall_continuousAt fun z hz => (hh z hz).1.continuousAt)
    (fun z hz => (hh z hz).2)
  have H : ∀ᶠ z in 𝓝[≠] c, ContinuousAt (l ∘ f) z ∧
      g (f z) - g (f c) = exp (l (f z)) * (f z - f c) := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [hf,hf.self_of_nhds.eventually (ball_mem_nhds _ hr)] with z hz hz'
    exact ⟨(hl.continuousAt (isOpen_ball.mem_nhds hz')).comp hz,by
      rw [hl' _ hz',mul_comm,← smul_eq_mul,sub_smul_dslope]⟩
  refine ⟨fun h => h.transfer (l:=fun z => -l (f z)) ?_,fun h => h.transfer (l:=l ∘ f) H⟩
  filter_upwards [H] with z hz
  exact ⟨hz.1.neg,by rw [hz.2,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]⟩

theorem plane_change {H : ℂ ≃ₜ ℂ} (hH : Surgery.PlaneQC H)
    (hf : ∀ᶠ z in 𝓝 c, ContinuousAt f z)
    (hp : Positive (fun z => f z - f c) c) :
    Positive (fun z => H (f z) - H (f c)) c := by
  obtain ⟨r,hr,l,hl,he⟩ := log_disk hH (f c)
  apply hp.transfer (l:=l ∘ f)
  filter_upwards [hp.isolated,hf.filter_mono nhdsWithin_le_nhds,
    nhdsWithin_le_nhds (hf.self_of_nhds.eventually (ball_mem_nhds _ hr))] with z hn hz hz'
  have hu : f z ∈ ball (f c) r \ {f c} := ⟨hz',sub_ne_zero.mp hn⟩
  refine ⟨(hl.continuousAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hu)).comp hz,?_⟩
  rw [comp_apply,he _ hu,div_mul_cancel₀ _ hn]

open Variation
variable {L : ℂ → ℂ ≃ₜ ℂ}

theorem close_secant {G : ℂ ≃ₜ ℂ} (h : ∀ z, Small G z) (x y : ℂ) :
    ‖G x - G y - (x-y)‖ ≤ 1/2 * ‖x-y‖ := by
  have hd : Differentiable ℝ G := fun z => (h z).smooth.differentiableAt one_ne_zero
  have he (z) (_ : z ∈ (univ : Set ℂ)) : ‖fderiv ℝ (⇑G - id) z‖ ≤ 1/2 := by
    rw [fderiv_sub (hd z) differentiableAt_id,fderiv_id]
    exact (h z).close.le
  have hh := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hd.sub differentiable_id) z) he (mem_univ y) (mem_univ x)
  simp only [Pi.sub_apply,id_eq,← dist_eq_norm] at hh
  rw [show G x - G y - (x-y) = G x - x - (G y - y) by ring]
  simpa only [dist_eq_norm] using hh

theorem inverse_motion (hf : ContinuousAt f c)
    (hl : ∀ z, ContinuousAt (fun t => L t z) c) (hs : ∀ᶠ t in 𝓝 c, ∀ z, Small (L t) z) :
    ContinuousAt (fun t => (L t).symm (f t)) c := by
  let y := (L c).symm (f c)
  have he := (hf.sub (hl y)).norm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h0 : ‖f c - L c y‖ < ε/2 := by simpa [y] using half_pos hε
  filter_upwards [hs,he.eventually (eventually_lt_nhds h0)] with t ht ht'
  let x := (L t).symm (f t)
  have hh := close_secant ht x y
  have hb := norm_sub_norm_le (x-y) (L t x - L t y)
  rw [norm_sub_rev (x-y),show L t x = f t from (L t).apply_symm_apply _] at hb
  rw [show L t x = f t from (L t).apply_symm_apply _] at hh
  change dist x y < ε
  rw [dist_eq_norm]
  change ‖f t - L t y‖ < ε/2 at ht'
  linarith

theorem moving_crossing (hf : AnalyticOnNhd ℂ f S)
    (hl : ∀ z, AnalyticOnNhd ℂ (fun t => L t z) S)
    (hs : ∀ t ∈ S, ∀ z, Small (L t) z)
    (ho : IsOpen S) (hp : IsPreconnected S) (hc : c ∈ S)
    (he : ∃ t ∈ S, f t ≠ L t ((L c).symm (f c))) :
    Positive (fun t => (L t).symm (f t) - (L c).symm (f c)) c := by
  let y := (L c).symm (f c)
  let u := fun t => (L t).symm (f t)
  let p := fun t => f t - L t y
  let q := fun t => u t - y
  have hu (t) (ht : t ∈ S) : ContinuousAt u t :=
    inverse_motion (hf t ht).continuousAt (fun z => (hl z t ht).continuousAt)
      (eventually_of_mem (ho.mem_nhds ht) hs)
  have hp' : Positive p c := by
    refine analytic_positive ((hf c hc).sub (hl y c hc)) (by simp [p,y]) ?_
    intro h
    obtain ⟨t,ht,hn⟩ := he
    exact hn (hf.eqOn_of_preconnected_of_eventuallyEq (hl y) hp hc
      (h.mono fun _ hz => sub_eq_zero.mp hz) ht)
  apply hp'.transfer (l:=fun z => -Complex.log (p z/q z))
  filter_upwards [hp'.isolated,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hc)] with t hn ht
  have ht' : L t (u t) = f t := (L t).apply_symm_apply _
  have hne : q t ≠ 0 := by
    intro he
    exact hn (sub_eq_zero.mpr (ht'.symm.trans (congrArg (L t) (sub_eq_zero.mp he))))
  have hh : p t/q t ∈ slitPlane := by
    have hh := close_secant (hs t ht) (u t) y
    rw [ht'] at hh
    have he : ‖p t - q t‖ < ‖q t‖ := hh.trans_lt (by
      change 1/2 * ‖q t‖ < ‖q t‖
      linarith [norm_pos_iff.mpr hne])
    rw [show p t/q t = 1 + (p t - q t)/q t by rw [sub_div (p t) (q t),div_self hne]; ring]
    apply mem_slitPlane_of_norm_lt_one
    rw [norm_div,div_lt_one (norm_pos_iff.mpr hne)]
    exact he
  have ha : ContinuousAt p t := (hf t ht).continuousAt.sub (hl y t ht).continuousAt
  have hb : ContinuousAt q t := (hu t ht).sub continuousAt_const
  refine ⟨((ha.div hb hne).clog hh).neg,?_⟩
  change q t = exp (-Complex.log (p t/q t)) * p t
  rw [exp_neg,exp_log (slitPlane_ne_zero hh),inv_div,div_mul_cancel₀ _ hn]

end LocalDegree

end LeanLibrary.Tuning
