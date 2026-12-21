module

public import LeanLibrary.ComplexDynamics.Tuning.Relative

/-! Bounded oscillation of the lifted difference quotient on all small circles. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

def LogAt (H : ℂ ≃ₜ ℂ) (l : ℂ → ℂ) (x : ℂ) (r : ℝ) : Prop :=
  ContinuousOn l (ball x r \ {x}) ∧ ∀ z ∈ ball x r \ {x},
    Complex.exp (l z) = (H z - H x) / (z-x)

theorem log_disk (h : PlaneQC H) (x : ℂ) : ∃ r > 0, ∃ l, LogAt H l x r := by
  obtain ⟨U,l,hu,hs,hc,he⟩ := h.direct {x} x rfl
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (hs rfl))
  exact ⟨r,hr,l,hc.mono (fun _ hz => ⟨hb hz.1,hz.2⟩),fun _ hz => he _ ⟨hb hz.1,hz.2⟩⟩

theorem log_local (h : PlaneQC H) (hl : LogAt H l x r) :
    ∃ δ > 0, ∃ M : ℝ, ∀ y ∈ ball x r \ {x}, ∀ z ∈ ball x r,
      ‖z-y‖ < δ * ‖y-x‖ → ‖l z-l y‖ ≤ M := by
  obtain ⟨d,hd,hq⟩ := relative_control h
  let δ := min d (1/2)
  have hp : 0 < δ := lt_min hd (by norm_num)
  let A := closedBall (1:ℂ) (1/2)
  have ha (z) (hz : z ∈ A) : z ∈ slitPlane := slit_of_close
    (by rw [← dist_eq_norm]; exact (mem_closedBall.mp hz).trans_lt (by norm_num))
  obtain ⟨M,hM⟩ := (isCompact_closedBall (1:ℂ) (1/2)).exists_bound_of_continuousOn
    (continuousOn_id.clog ha)
  refine ⟨δ,hp,M+M,fun y hy z hz hzy => ?_⟩
  let S := ball x r ∩ ball y (δ * ‖y-x‖)
  let u (w : ℂ) := (H w-H x)/(H y-H x)
  let v (w : ℂ) := (w-x)/(y-x)
  have hv : y-x ≠ 0 := sub_ne_zero.mpr hy.2
  have hu : H y-H x ≠ 0 := sub_ne_zero.mpr (H.injective.ne hy.2)
  have ht (w) (hw : w ∈ S) : ‖w-y‖ < δ * ‖y-x‖ := by rw [← dist_eq_norm]; exact hw.2
  have hm (w) (hw : w ∈ S) : u w ∈ A ∧ v w ∈ A := by
    have hh := ht w hw
    have he := hq y x w (by
      rw [norm_sub_rev x y]
      exact hh.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)))
    rw [norm_sub_rev (H x)] at he
    have hh' := hh.trans_le (mul_le_mul_of_nonneg_right (min_le_right d (1/2)) (norm_nonneg _))
    constructor
    · rw [show A = closedBall (1:ℂ) (1/2) from rfl,mem_closedBall,dist_eq_norm,
        show u w - 1 = (H w-H y)/(H y-H x) by
          unfold u; rw [← sub_sub_sub_cancel_right (H w) (H y) (H x),sub_div _ (H y - H x),div_self hu],
        norm_div,div_le_iff₀ (norm_pos_iff.mpr hu)]
      linarith
    · rw [show A = closedBall (1:ℂ) (1/2) from rfl,mem_closedBall,dist_eq_norm,
        show v w - 1 = (w-y)/(y-x) by
          unfold v; rw [← sub_sub_sub_cancel_right w y x,sub_div _ (y - x),div_self hv],
        norm_div,div_le_iff₀ (norm_pos_iff.mpr hv)]
      exact hh'.le
  have hs : S ⊆ ball x r \ {x} := by
    intro w hw
    refine ⟨hw.1,fun e => ?_⟩
    have hh := slitPlane_ne_zero (ha _ (hm w hw).2)
    exact hh (by simp [v,show w = x from e])
  have hyS : y ∈ S := ⟨hy.1,mem_ball_self (mul_pos hp (norm_pos_iff.mpr hv))⟩
  have hzS : z ∈ S := ⟨hz,mem_ball.mpr (by rwa [dist_eq_norm])⟩
  have he : EqOn (fun w => l w-l y) (fun w => Complex.log (u w) - Complex.log (v w)) S := by
    refine log_rigid ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      ((hl.1.mono hs).sub continuousOn_const)
      (((show ContinuousOn u S by unfold u; fun_prop).clog (fun w hw => ha _ (hm w hw).1)).sub
        ((show ContinuousOn v S by unfold v; fun_prop).clog (fun w hw => ha _ (hm w hw).2)))
      (fun w hw => ?_) hyS (by simp [u,v,div_self hu,div_self hv])
    rw [Complex.exp_sub,Complex.exp_sub,hl.2 _ (hs hw),hl.2 _ hy,
      Complex.exp_log (slitPlane_ne_zero (ha _ (hm w hw).1)),
      Complex.exp_log (slitPlane_ne_zero (ha _ (hm w hw).2))]
    unfold u v
    exact div_div_div_comm _ _ _ _
  rw [show l z-l y = _ from he hzS]
  exact norm_sub_le_of_le (hM _ (hm z hzS).1) (hM _ (hm z hzS).2)

theorem connected_bound {ι : Type*} (F : ι → ℂ → ℂ) (hc : IsConnected K) (hk : IsCompact K)
    (hx : x ∈ K) (hr : 0 < r)
    (h : ∀ i, ∀ z ∈ K, ∀ w ∈ K, dist w z < r → ‖F i w - F i z‖ ≤ C) :
    ∃ B : ℝ, ∀ z ∈ K, ∀ i, ‖F i z - F i x‖ ≤ B := by
  let P (z w : ℂ) := ∃ B : ℝ, ∀ i, ‖F i w - F i z‖ ≤ B
  have hp (z) (hz : z ∈ K) : P x z := by
    refine hc.isPreconnected.induction₂ P ?_ ?_ ?_ hx hz
    · intro a ha
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr)]
        with b hb hd using ⟨C,fun i => h i a ha b hb hd⟩
    · rintro a b c _ _ _ ⟨A,ha⟩ ⟨B,hb⟩
      exact ⟨B+A,fun i => (norm_sub_le_norm_sub_add_norm_sub _ (F i b) _).trans
        (add_le_add (hb i) (ha i))⟩
    · rintro a b _ _ ⟨A,ha⟩
      exact ⟨A,fun i => by rw [norm_sub_rev]; exact ha i⟩
  refine hk.induction_on (p:=fun S => ∃ B : ℝ, ∀ z ∈ S, ∀ i, ‖F i z - F i x‖ ≤ B)
    ⟨0,fun _ hz => hz.elim⟩ ?_ ?_ ?_
  · rintro _ _ hs ⟨A,ha⟩
    exact ⟨A,fun z hz => ha z (hs hz)⟩
  · rintro _ _ ⟨A,ha⟩ ⟨B,hb⟩
    exact ⟨max A B,fun z hz i => hz.elim
      (fun hw => le_max_of_le_left (ha z hw i)) (fun hw => le_max_of_le_right (hb z hw i))⟩
  · intro a ha
    obtain ⟨A,hh⟩ := hp a ha
    exact ⟨ball a r ∩ K,inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr))
      self_mem_nhdsWithin,C+A,fun z hz i =>
        (norm_sub_le_norm_sub_add_norm_sub _ (F i a) _).trans
          (add_le_add (h i a ha z hz.2 hz.1) (hh i))⟩

theorem log_circle (h : PlaneQC H) (hl : LogAt H l x r) :
    ∃ M : ℝ, ∀ z ∈ ball x r \ {x}, ∀ a : ℂ, ‖a‖ = 1 →
      ‖l (x+a*(z-x))-l z‖ ≤ M := by
  obtain ⟨δ,hd,C,hc⟩ := log_local h hl
  let F (z : ↥(ball x r \ {x})) (a : ℂ) := l (x+a*(z.val-x))
  have hm (z : ↥(ball x r \ {x})) (a : ℂ) (ha : a ∈ sphere (0:ℂ) 1) :
      x+a*(z.val-x) ∈ ball x r \ {x} ∧ ‖x+a*(z.val-x)-x‖ = ‖z.val-x‖ := by
    have hh : ‖x+a*(z.val-x)-x‖ = ‖z.val-x‖ := by
      simp only [add_sub_cancel_left,norm_mul,show ‖a‖ = 1 by simpa using ha,one_mul]
    refine ⟨⟨?_,fun he => ?_⟩,hh⟩
    · rw [mem_ball,dist_eq_norm,hh,← dist_eq_norm]; exact z.property.1
    rw [show x+a*(z.val-x) = x from he,sub_self,norm_zero,eq_comm,norm_eq_zero,sub_eq_zero] at hh
    exact z.property.2 hh
  have hs := isConnected_sphere LeanLibrary.FullPlaneDomains.plane_rank (0:ℂ) zero_le_one
  have h₁ : (1:ℂ) ∈ sphere (0:ℂ) 1 := by simp
  have he (z) (a) (ha : a ∈ sphere (0:ℂ) 1) (b) (hb : b ∈ sphere (0:ℂ) 1) (he : dist b a < δ) :
      ‖F z b - F z a‖ ≤ C := by
    refine hc _ (hm z a ha).1 _ (hm z b hb).1.1 ?_
    rw [(hm z a ha).2,add_sub_add_left_eq_sub,← sub_mul,norm_mul,← dist_eq_norm]
    exact mul_lt_mul_of_pos_right he (norm_pos_iff.mpr (sub_ne_zero.mpr z.property.2))
  obtain ⟨M,hM⟩ := connected_bound F hs (isCompact_sphere _ _) h₁ hd he
  refine ⟨M,fun z hz a ha => ?_⟩
  simpa [F] using hM a (by simpa using ha) ⟨z,hz⟩

end LeanLibrary.Tuning
