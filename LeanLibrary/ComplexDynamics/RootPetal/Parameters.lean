module

public import LeanLibrary.ComplexDynamics.LiftedHorn.Result

/-! Holomorphic perturbations near the primary roots. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RootPetal

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.CommonPetal LeanLibrary.LiftedHorn LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.CriticalInverse LeanLibrary.AnalyticMotion LeanLibrary.HyperbolicComponents
open LeanLibrary.MovingFlight LeanLibrary.HolomorphicCollar
variable {f Z : ℂ → ℂ} {z w x u : ℂ} {r C δ : ℝ} {n l : ℕ} {Y G : ℂ → ℂ → ℂ}

theorem radius :
    ∃ δ > 0, δ ≤ (1:ℝ)/4 ∧ ∀ u ∈ ball (-1:ℂ) δ, ‖turn u‖ ≤ 2 := by
  have ha : AnalyticAt ℂ turn (-1) := (analyticAt_const.fun_mul analyticAt_id).cexp
  have hs : turn (-1) = 1 := by
    have hh := turn_shift (-1) 1
    rw [Nat.cast_one,neg_add_cancel] at hh
    simpa [turn] using hh.symm
  have hc : ‖turn (-1)‖ < 2 := by rw [hs,norm_one];norm_num
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff_ball.mp
    (ha.continuousAt.norm.eventually (gt_mem_nhds hc))
  exact ⟨min r (1/4),by positivity,min_le_right _ _,fun _ hu =>
    (hb _ (ball_subset_ball (min_le_left _ _) hu)).le⟩

theorem input_angle (hu : u ∈ ball (-1:ℂ) δ) (hd : δ ≤ 1/4) (n : ℕ) :
    u ∈ closedBall (0:ℂ) 2 ∧ angle n u ≠ 0 ∧ |(angle n u).im| ≤ (angle n u).re ∧
    |(angle n u)⁻¹.re-((n:ℝ)+1)| < 1/2 := by
  rw [mem_ball,dist_eq_norm,sub_neg_eq_add] at hu
  have he := abs_re_le_norm (u+1)
  have hi := abs_im_le_norm (u+1)
  rw [add_re,one_re] at he
  rw [add_im,one_im,add_zero] at hi
  have hh : |((n:ℂ)-u).im| < ((n:ℂ)-u).re := by
    rw [sub_im,sub_re,natCast_re,natCast_im,zero_sub,abs_neg]
    linarith [(abs_le.mp he).2,Nat.cast_nonneg (α := ℝ) n]
  have hn : (n:ℂ)-u ≠ 0 := by
    intro ht
    rw [ht] at hh
    simp at hh
  refine ⟨?_,inv_ne_zero hn,?_,?_⟩
  · rw [mem_closedBall_zero_iff]
    have ht := norm_sub_le (u+1) 1
    rw [add_sub_cancel_right,norm_one] at ht
    linarith
  · rw [angle,inv_im,inv_re,abs_div,abs_neg,abs_of_nonneg (normSq_nonneg _)]
    exact div_le_div_of_nonneg_right hh.le (normSq_nonneg _)
  · rw [angle,inv_inv,sub_re,natCast_re,show (n:ℝ)-u.re-(n+1) = -(u.re+1) by ring,abs_neg]
    linarith

theorem multiplier_eq (n : ℕ) (u : ℂ) : turn (-(angle n u)⁻¹) = turn u := by
  rw [← turn_shift (-(angle n u)⁻¹) n,angle,inv_inv,neg_sub,sub_add_cancel]

theorem inputs (hd : δ ≤ 1/4) (hr : 0 < r) :
    ∀ᶠ n in atTop, LeanLibrary.FamilyReturn.Inputs
      (fun _ => Qzero) (fun _ => univ) (angle n) (ball (-1:ℂ) δ) r := by
  filter_upwards [LeanLibrary.PhaseTargets.angle_small 2 hr] with n hn
  have hh (u) (hu : u ∈ ball (-1:ℂ) δ) := hn _ (input_angle hu hd n).1
  refine ⟨isOpen_ball,fun _ _ => Or.inl ⟨rfl,rfl⟩,?_,fun _ hu => (hh _ hu).2,
    fun _ hu => (hh _ hu).1,?_⟩
  · intro p _
    change AnalyticAt ℂ (fun q : ℂ × ℂ => q.2 + (27/16)*q.2^2) p
    exact analyticAt_snd.fun_add (analyticAt_const.fun_mul (analyticAt_snd.pow 2))
  · intro u hu
    obtain ⟨_,ha,hb,_⟩ := input_angle hu hd n
    exact ⟨ha,hb.trans (le_abs_self _)⟩

end LeanLibrary.RootPetal
