module

public import LeanLibrary.ComplexDynamics.Surgery.Escape
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Reduction of the analytic hypotheses to a positive Jacobian on the transition collar. -/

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

open LeanLibrary.ReturnFilledSet
variable {D E : Set ℂ} {P : ℂ[X]}

def first (g : ℂ → ℂ) (z : ℂ) := wirtingerDeriv g z 1
def second (g : ℂ → ℂ) (z : ℂ) := conjWirtingerDeriv g z 1

theorem first_continuous (hg : ContDiff ℝ 1 g) : Continuous (first g) := by
  have he : first g = fun z => fderiv ℝ g z 1 - second g z := by
    funext z
    rw [fderiv_eq_wirtingerPartsCLM]
    simp only [first,second,wirtingerPartsCLM_apply,smul_eq_mul,map_one,one_mul,add_sub_cancel_right]
  rw [he]
  exact ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).sub
    (hg.continuous_conjWirtingerDeriv_apply _)

theorem second_zero {z : ℂ} (h : DifferentiableAt ℂ g z) : second g z = 0 := by
  simp [second,h.conjWirtingerDeriv_eq_zero]

theorem parts_lt {z : ℂ} (h : 0 < (fderiv ℝ g z).det) : ‖second g z‖ < ‖first g z‖ := by
  rw [fderiv_eq_wirtingerPartsCLM,wirtinger_det] at h
  change 0 < ‖first g z‖ ^ 2 - ‖second g z‖ ^ 2 at h
  nlinarith [norm_nonneg (first g z), norm_nonneg (second g z)]

/-- On a compact collar, the best pointwise ratio is attained. -/
theorem collar_bound {S : Set ℂ} (hc : ContDiff ℝ 1 g) (hs : IsCompact S)
    (hj : ∀ z ∈ S, 0 < (fderiv ℝ g z).det)
    (ho : ∀ z ∉ S, second g z = 0) :
    ∃ k : ℝ≥0, k < 1 ∧ ∀ z, ‖second g z‖ ≤ (k:ℝ) * ‖first g z‖ := by
  have hn (z) (hz : z ∈ S) : 0 < ‖first g z‖ :=
    (norm_nonneg _).trans_lt (parts_lt (hj z hz))
  rcases S.eq_empty_or_nonempty with h|h
  · exact ⟨0,zero_lt_one,fun z => by simp [ho z (by simp [h])]⟩
  let r (z : ℂ) := ‖second g z‖ / ‖first g z‖
  have hcont : ContinuousOn r S := (hc.continuous_conjWirtingerDeriv_apply 1).norm.continuousOn.div
    (first_continuous hc).norm.continuousOn (fun z hz => (hn z hz).ne')
  obtain ⟨x,hx,he⟩ := hs.exists_isMaxOn h hcont
  refine ⟨⟨r x,by unfold r; positivity⟩,?_,fun z => ?_⟩
  · exact (div_lt_one (hn x hx)).mpr (parts_lt (hj x hx))
  by_cases hz : z ∈ S
  · exact (div_le_iff₀ (hn z hz)).mp (he hz)
  rw [ho z hz,norm_zero]
  exact mul_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

theorem regular_smooth {z : ℂ} (hc : ContDiff ℝ 1 g) (hk : k < 1)
    (hle : ∀ x, ‖second g x‖ ≤ (k:ℝ) * ‖first g x‖)
    (hz : 0 < (fderiv ℝ g z).det) :
    RegularAt g (fun x => wirtingerPartsCLM (first g x) (second g x)) z := by
  have he : (fun x => wirtingerPartsCLM (first g x) (second g x)) = fderiv ℝ g :=
    funext fun _ => (fderiv_eq_wirtingerPartsCLM _ _).symm
  rw [he]
  obtain ⟨L,hL⟩ := parts_invertible (parts_lt hz)
  have ht := hc.hasStrictFDerivAt (x:=z) one_ne_zero
  rw [← he] at ht
  change HasStrictFDerivAt g (wirtingerPartsCLM (first g z) (second g z)) z at ht
  rw [← hL] at ht
  let e := ht.toOpenPartialHomeomorph g
  let V : Opens ℂ := ⟨ball z 1 ∩ e.source,isOpen_ball.inter e.open_source⟩
  have hb : IsBounded (V : Set ℂ) := isBounded_ball.subset inter_subset_left
  have hd := hc.continuous_fderiv one_ne_zero
  have hk' : (k:ℝ) < 1 := by exact_mod_cast hk
  refine ⟨V,(1+(k:ℝ))/(1-k),⟨mem_ball_self one_pos,ht.mem_toOpenPartialHomeomorph_source⟩,
    hb,e.injOn.mono inter_subset_right,hasWeakFDerivOn_of_differentiableOn
      (hd.continuousOn.locallyIntegrableOn V.isOpen.measurableSet)
      (fun x _ => hc.differentiable one_ne_zero x),?_,by positivity,.of_forall fun x => ?_⟩
  · exact (memLpLoc_iff.mp hd.continuousOn.memLpLoc _ (subset_univ _) hb.isCompact_closure).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  · refine ⟨(hc.differentiable one_ne_zero x).hasFDerivAt,?_⟩
    rw [fderiv_eq_wirtingerPartsCLM]
    exact (wirtinger_distortion _ _ hk (hle x)).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

theorem analytic_det {z : ℂ} (h : DifferentiableAt ℂ g z) (hn : deriv g z ≠ 0) :
    0 < (fderiv ℝ g z).det := by
  rw [fderiv_eq_wirtingerPartsCLM,wirtinger_det,h.conjWirtingerDeriv_eq_zero,
    h.wirtingerDeriv_eq_fderiv]
  simpa only [fderiv_apply_one_eq_deriv,zero_apply,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),sub_zero] using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)

theorem smooth_piecewise {S : Set ℂ} (hc : ContDiff ℝ 1 g) (hs : IsCompact S)
    (hj : ∀ z ∈ S, 0 < (fderiv ℝ g z).det)
    (ho : ∀ z ∉ S, DifferentiableAt ℂ g z) :
    ∃ k : ℝ≥0, k < 1 ∧ Piecewise g (first g) (second g) k := by
  obtain ⟨k,hk,hb⟩ := collar_bound hc hs hj (fun z hz => second_zero (ho z hz))
  refine ⟨k,hk,hc.continuous,(first_continuous hc).measurable,
    (hc.continuous_conjWirtingerDeriv_apply 1).measurable,hb,?_⟩
  intro x
  by_cases hx : x ∈ S
  · have hp : Continuous (fun z => (fderiv ℝ g z).det) :=
      ContinuousLinearMap.continuous_det.comp (hc.continuous_fderiv one_ne_zero)
    refine Or.inr ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((hp.tendsto x).eventually (lt_mem_nhds (hj x hx)))] with z hz
    exact regular_smooth hc hk hb hz
  have ha : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ g z :=
    (hs.isClosed.isOpen_compl.eventually_mem hx).mono ho
  have han := analyticAt_iff_eventually_differentiableAt.mpr ha
  rcases han.deriv.eventually_eq_zero_or_eventually_ne_zero with he|he
  · left
    obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp (ha.and he)
    have hd : DifferentiableOn ℂ g (ball x r) := fun _ hz =>
      (hr' hz).1.differentiableWithinAt
    filter_upwards [ball_mem_nhds x hr] with z hz
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x r).isPreconnected hd
      (fun _ hw => (hr' hw).2) hz (mem_ball_self hr)
  · right
    filter_upwards [he,ha.filter_mono nhdsWithin_le_nhds] with z hn hz
    exact regular_smooth hc hk hb (analytic_det hz hn)

end LeanLibrary.Surgery
