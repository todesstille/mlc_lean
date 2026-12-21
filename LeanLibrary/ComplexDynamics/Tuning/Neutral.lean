module

public import LeanLibrary.ComplexDynamics.Tuning.Oscillation
import TauCeti.Analysis.Normed.Module.Connected

/-! The multiplier at an indifferent fixed point is unchanged under a plane quasiconformal conjugacy. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

theorem log_turn (h : PlaneQC H) (hr : 0 < r) (hl : LogAt H l x r) :
    ∃ B : ℝ, ∀ {f : ℂ → ℂ} {a : ℂ}, HasDerivAt f a x → f x = x → ‖a‖ = 1 →
      ∀ᶠ z in 𝓝[≠] x, ‖l (f z)-l z‖ ≤ B := by
  obtain ⟨δ,hd,C,hc⟩ := log_local h hl
  obtain ⟨M,hm⟩ := log_circle h hl
  refine ⟨C+M,?_⟩
  intro f a hf hx ha
  have hh : ∀ᶠ z in 𝓝[≠] x, z ∈ ball x r \ {x} :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin
  have hh' : ∀ᶠ z in 𝓝[≠] x, f z ∈ ball x r :=
    hf.continuousAt.continuousWithinAt.preimage_mem_nhdsWithin (hx.symm ▸ ball_mem_nhds _ hr)
  filter_upwards [hh,hh',mem_nhdsWithin_of_mem_nhds (hf.isLittleO.bound (half_pos hd))]
    with z hz hz' hd'
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (show z ≠ x from hz.2))
  have he : ‖x+a*(z-x)-x‖ = ‖z-x‖ := by rw [add_sub_cancel_left,norm_mul,ha,one_mul]
  have hw : x+a*(z-x) ∈ ball x r \ {x} := by
    refine ⟨?_,fun e => ?_⟩
    · rw [mem_ball,dist_eq_norm,he,← dist_eq_norm]; exact hz.1
    rw [show x+a*(z-x) = x from e,sub_self,norm_zero] at he
    exact hn.ne he
  refine (norm_sub_le_norm_sub_add_norm_sub _ (l (x+a*(z-x))) _).trans
    (add_le_add (hc _ hw _ hz' ?_) (hm _ hz a ha))
  simp only [hx,smul_eq_mul] at hd'
  rw [he,← sub_sub,mul_comm a]
  exact hd'.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hd) hn)

theorem log_limit_nonzero (ht : Tendsto (Complex.exp ∘ l) (𝓝[≠] x) (𝓝 a))
    (hc : ∀ᶠ z in 𝓝[≠] x, ContinuousAt l z)
    (ha : a ≠ 0) :
    ∃ b : ℂ, Complex.exp b = a ∧ Tendsto l (𝓝[≠] x) (𝓝 b) := by
  have he := ht.div_const a
  rw [div_self ha] at he
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhdsWithin_iff.mp
    (hc.and (he.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane)))
  let S := ball x r \ {x}
  let g (z) := Complex.log (Complex.exp (l z) / a)
  have hg : ContinuousOn g S :=
    ContinuousOn.clog ((continuous_exp.comp_continuousOn
      (continuousOn_of_forall_continuousAt fun z hz => (hs hz).1)).div_const a)
      (fun z hz => (hs hz).2)
  have hi := isConnected_ball_sdiff_singleton LeanLibrary.FullPlaneDomains.plane_rank x hr
  obtain ⟨t,ht'⟩ := hi.nonempty
  have h₁ (z) : Complex.exp (g z) = Complex.exp (l z) / a :=
    Complex.exp_log (div_ne_zero (Complex.exp_ne_zero _) ha)
  have h₂ : Complex.exp (l t - g t) = a := by
    rw [Complex.exp_sub,h₁,div_div_cancel₀ (Complex.exp_ne_zero _)]
  have heq : EqOn l (fun z => g z + (l t - g t)) S := by
    refine log_rigid hi.isPreconnected (continuousOn_of_forall_continuousAt fun z hz => (hs hz).1)
      (hg.add continuousOn_const) (fun z _ => ?_) ht' (by ring)
    rw [Complex.exp_add,h₂,h₁,div_mul_cancel₀ _ ha]
  have htg : Tendsto g (𝓝[≠] x) (𝓝 0) := by
    have h := (continuousAt_clog one_mem_slitPlane).tendsto.comp he
    rw [Complex.log_one] at h
    exact h
  refine ⟨_,h₂,?_⟩
  have ht'' := htg.add_const (l t - g t)
  rw [zero_add] at ht''
  exact ht''.congr' (eventually_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds _ hr)) self_mem_nhdsWithin) fun _ hz => (heq hz).symm)

theorem log_limit (ht : Tendsto (Complex.exp ∘ l) (𝓝[≠] x) (𝓝 a))
    (hc : ∀ᶠ z in 𝓝[≠] x, ContinuousAt l z)
    (hb : ∀ᶠ z in 𝓝[≠] x, ‖l z‖ ≤ C) :
    ∃ b : ℂ, Complex.exp b = a ∧ Tendsto l (𝓝[≠] x) (𝓝 b) := by
  have ha : a ≠ 0 := by
    have hh : Real.exp (-C) ≤ ‖a‖ := by
      apply ge_of_tendsto ht.norm
      filter_upwards [hb] with z hz
      rw [comp_apply,norm_exp]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (abs_re_le_norm (l z))).1])
    exact norm_pos_iff.mp ((Real.exp_pos _).trans_le hh)
  exact log_limit_nonzero ht hc ha

theorem telescoping (hf : Tendsto f (𝓝[≠] x) (𝓝[≠] x))
    (hl : Tendsto (fun z => l (f z)-l z) (𝓝[≠] x) (𝓝 b)) (n : ℕ) :
    Tendsto (fun z => l (f^[n] z)-l z) (𝓝[≠] x) (𝓝 (n*b)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := (hl.comp (hf.iterate n)).add ih
    simp only [comp_def,sub_add_sub_cancel] at hh
    simpa only [iterate_succ_apply',Nat.cast_succ,add_mul,one_mul,add_comm b] using hh

/-- Both rational and irrational rotations are covered. No assumption
on the target multiplier, local linearization or accessibility. -/
theorem neutral_multiplier (h : PlaneQC H) (ho : ∀ᶠ z in 𝓝[≠] x, ContinuousAt f z)
    (hf : HasDerivAt f a x) (hx : f x = x) (ha : ‖a‖ = 1)
    (hg : HasDerivAt g b (H x)) (he : ∀ᶠ z in 𝓝 x, H (f z) = g (H z)) :
    b = a := by
  obtain ⟨r,hr,l,hl⟩ := log_disk h x
  obtain ⟨B,hB⟩ := log_turn h hr hl
  have hn := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  have ht := hf.tendsto_nhdsNE hn
  rw [hx] at ht
  have hh : Tendsto H (𝓝[≠] x) (𝓝[≠] H x) :=
    tendsto_nhdsWithin_iff.mpr ⟨H.continuous.continuousWithinAt,
      eventually_mem_nhdsWithin.mono fun _ hz => H.injective.ne hz⟩
  have hs : ∀ᶠ z in 𝓝[≠] x, z ∈ ball x r \ {x} :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin
  have hL : ∀ᶠ z in 𝓝[≠] x, ContinuousAt l z :=
    hs.mono fun _ hz => hl.1.continuousAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz)
  have hF : ∀ᶠ z in 𝓝[≠] x, ContinuousAt (fun w => l (f w)-l w) z := by
    filter_upwards [hL,ht.eventually hL,ho] with z hz hz' hf' using
      (hz'.comp hf').sub hz
  have hlim : Tendsto (Complex.exp ∘ fun z => l (f z)-l z) (𝓝[≠] x) (𝓝 (b/a)) := by
    refine ((hg.tendsto_slope.comp hh).div hf.tendsto_slope hn).congr' ?_
    have hfix := he.self_of_nhds
    rw [hx] at hfix
    filter_upwards [hs,ht.eventually hs,mem_nhdsWithin_of_mem_nhds he] with z hz hz' hz''
    rw [Pi.div_apply,comp_apply,comp_apply,Complex.exp_sub,hl.2 _ hz',hl.2 _ hz,
      slope_def_field,slope_def_field,hx,← hz'',← hfix]
    exact div_div_div_comm _ _ _ _
  obtain ⟨b',he',hb⟩ := log_limit hlim hF (hB hf hx ha)
  have hz : b' = 0 := by
    by_contra hn'
    obtain ⟨n,hn''⟩ := exists_nat_gt (B / ‖b'‖)
    have h₁ := le_of_tendsto (telescoping ht hb n).norm
      (hB (hf.iterate x hx n) (IsFixedPt.iterate hx n) (by rw [norm_pow,ha,one_pow]))
    rw [norm_mul,Complex.norm_natCast] at h₁
    exact (div_lt_iff₀ (norm_pos_iff.mpr hn')).mp hn'' |>.not_ge h₁
  rw [hz,Complex.exp_zero] at he'
  exact (div_eq_one_iff_eq hn).mp he'.symm

end LeanLibrary.Tuning
