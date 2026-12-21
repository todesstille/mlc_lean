module

public import LeanLibrary.ComplexDynamics.RegularOrbit.Neighborhood

/-! Following the inverse branch when the center varies, including edge points. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RegularOrbit

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {f h Y X W Z : ℂ → ℂ} {z w a t : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

variable {x y u b : ℂ} {U V : ℂ → ℂ}

def moving (f : ℂ → ℂ) (x : ℂ) := invFunOn f (ball x (rad/2))

theorem Safe.moving_eq (hx : Safe f x) (hf : f ∈ baseClass) (hy : y ∈ ball (f x) (rad/80)) :
    moving f x y = branch f x y := by
  have hm := hx.solve hf hy
  have hi := (hx.disk hf).injective.mono
    (ball_subset_ball (by linarith [rad_pos] : rad/2 ≤ rad))
  have hz : branch f x y ∈ ball x (rad/2) := by
    rw [mem_ball,dist_eq_norm] at hy ⊢
    linarith [hm.2.2,rad_pos]
  exact (congrArg (moving f x) hm.2.1.symm).trans (hi.leftInvOn_invFunOn hz)


/-- For a moving center it suffices to be continuous at the point of interest.
Outside the set of regular centers, invFunOn need not have chosen this branch.
We therefore also check uniqueness for all sufficiently close centers. -/
theorem analytic_branch (hf : f ∈ baseClass) (hx : Safe f (X w)) (hc : ContinuousAt X w)
    (hy : Y w ∈ ball (f (X w)) (rad/80)) (ha : AnalyticAt ℂ Y w) :
    AnalyticAt ℂ (fun z => moving f (X z) (Y z)) w := by
  let G := branch f (X w) ∘ Y
  have hg : AnalyticAt ℂ G w := (hx.inverse hf _ hy).comp ha
  have hm := hx.solve hf hy
  have hsmall : ‖G w-X w‖ < rad/2 := by
    change ‖branch f (X w) (Y w)-X w‖ < rad/2
    rw [mem_ball,dist_eq_norm] at hy
    linarith [hm.2.2,rad_pos]
  have hc' : ∀ᶠ z in 𝓝 w, ‖X z-X w‖ < rad/4 :=
    by simpa only [Metric.mem_ball,dist_eq_norm] using
      (show ∀ᶠ z in 𝓝 w, X z ∈ ball (X w) (rad/4) from
        hc.preimage_mem_nhds (ball_mem_nhds _ (by linarith [rad_pos])))
  have hg' : ∀ᶠ z in 𝓝 w, ‖G z-X z‖ < rad/2 :=
    (hg.continuousAt.sub hc).norm.eventually (gt_mem_nhds hsmall)
  have hy' : ∀ᶠ z in 𝓝 w, Y z ∈ ball (f (X w)) (rad/80) :=
    ha.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hy)
  apply hg.congr
  filter_upwards [hc',hg',hy'] with z hz hu hv
  have he : f (G z) = Y z := (hx.solve hf hv).2.1
  have hgz : G z ∈ ball (X z) (rad/2) := by
    rw [mem_ball,dist_eq_norm]; linarith [rad_pos]
  have hi : InjOn f (ball (X z) (rad/2)) := by
    intro b hb c hc' heq
    have H {v : ℂ} (hv : v ∈ ball (X z) (rad/2)) : v ∈ ball (X w) rad := by
      rw [mem_ball,dist_eq_norm] at hv ⊢
      linarith [rad_pos,norm_sub_le_norm_sub_add_norm_sub v (X z) (X w)]
    exact (hx.disk hf).injective (H hb) (H hc') heq
  exact (hi.leftInvOn_invFunOn hgz).symm.trans (congrArg (moving f (X z)) he)

def back (f : ℂ → ℂ) (b x y : ℂ) := moving f x y / b

def scale (ε : ℝ) := min (rad/100) (ε/100)

theorem scale_pos (he : 0 < ε) : 0 < scale ε :=
  lt_min (div_pos rad_pos (by norm_num)) (by positivity)

theorem norm_half (hb : ‖b-1‖ < rad) : 1/2 < ‖b‖ := by
  have ht := norm_sub_norm_le (1:ℂ) b
  rw [norm_one,norm_sub_rev] at ht
  unfold rad at hb
  linarith

theorem Safe.back_step (hx : Safe f x) (hf : f ∈ baseClass)
    (hb : ‖b-1‖ < scale ε) (hy : ‖y-f x‖ < scale ε) :
    twist f b (back f b x y) = y ∧ ‖back f b x y - x‖ < ε := by
  obtain ⟨hb1,hb2⟩ := lt_min_iff.mp hb
  obtain ⟨hy1,hy2⟩ := lt_min_iff.mp hy
  have hn := norm_half (b := b) (by linarith [rad_pos])
  have hn' : 0 < ‖b‖ := by linarith
  have hm := mem_ball.mpr (show dist y (f x) < rad/80 by
    rw [dist_eq_norm]; linarith [rad_pos])
  obtain ⟨_,he,hu⟩ := hx.solve hf hm
  have hi : b * back f b x y = branch f x y := by
    rw [back,mul_div_cancel₀ _ (norm_pos_iff.mp hn'),hx.moving_eq hf hm]
  refine ⟨by rw [twist,hi,he],?_⟩
  have hg := norm_add_le (branch f x y - x) (-(b-1)*x)
  rw [show branch f x y - x + -(b-1)*x = b*(back f b x y - x) by rw [mul_sub,hi];ring,
    norm_mul,norm_mul,norm_neg] at hg
  linarith [mul_le_mul_of_nonneg_right hn.le (norm_nonneg (back f b x y - x)),
    mul_le_mul_of_nonneg_left (show ‖x‖ ≤ 1 by linarith [hx.small]) (norm_nonneg (b-1)),
    norm_nonneg (b-1)]

theorem analytic_back (hf : f ∈ baseClass) (hx : Safe f (X w)) (hc : ContinuousAt X w)
    (hb : ‖b-1‖ < scale ε) (hy : ‖Y w-f (X w)‖ < scale ε) (ha : AnalyticAt ℂ Y w) :
    AnalyticAt ℂ (fun z => back f b (X z) (Y z)) w := by
  have ht := (lt_min_iff.mp hy).1
  have hm : Y w ∈ ball (f (X w)) (rad/80) := by
    rw [mem_ball,dist_eq_norm]; linarith [rad_pos]
  obtain ⟨hn,_⟩ := lt_min_iff.mp hb
  have hn' := norm_half (b := b) (by linarith [rad_pos])
  exact (analytic_branch hf hx hc hm ha).div analyticAt_const
    (norm_pos_iff.mp (by linarith : 0 < ‖b‖))

end LeanLibrary.RegularOrbit
