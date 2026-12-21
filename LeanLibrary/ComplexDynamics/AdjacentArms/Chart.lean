module

public import LeanLibrary.ComplexDynamics.FiniteLimbScale.Result

/-! Two neighboring primary limbs supply the missing ends of the crossing. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AdjacentArms

open Complex Function Set Filter Metric Topology

open LeanLibrary.LiftedFamily LeanLibrary.OuterBridge LeanLibrary.PrimaryRotationSize
open LeanLibrary.PrimaryCubicUpper LeanLibrary.MeridianArc LeanLibrary.AdjacentCuts
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.CardioidPortrait
open LeanLibrary.HyperbolicComponents LeanLibrary.BottomCut LeanLibrary.TraceBarrier
open LeanLibrary.PeriodicDirections LeanLibrary.UnitFractionOrbit LeanLibrary.CriticalShot
variable {B R : ℝ} {n p m : ℕ} {x y a c : ℂ} {V : Set ℂ}

theorem vertex (p : ℕ) :
    plane p 0 = cardioidParam (primaryMultiplier p) := by
  simp only [plane,angle,sub_zero,LiftedFamily.param,primaryMultiplier,
    LiftedPortrait.internalRotation,one_div,ofReal_inv,ofReal_natCast,
    LogarithmicRotation.turn,LogarithmicRotation.kappa]
  congr 2
  exact mul_comm _ _

/-- A fixed disc in the moving chart contains a complete copy of
each adjacent primary limb, including its root. -/
theorem chart (R : ℝ) :
    ∃ B > R, ∀ᶠ m : ℕ in atTop, ∀ p : ℕ, 1 < p → m ≤ 2*p →
    ∀ a : ℂ, ‖a‖ ≤ 1 → plane m a = plane p 0 →
    ∃ L : Set ℂ, IsCompact L ∧ IsPreconnected L ∧ a ∈ L ∧
      (∀ x, ‖x‖ ≤ R → plane m x ∈ limb p → x ∈ L) ∧
      ∀ z ∈ L, ‖z‖ ≤ B ∧ (z = a ∨ z.im < 0 ∧ plane m z ∈ limb p) := by
  obtain ⟨C,hC,hu⟩ := PrimaryCubicUpper.radius
  let B := max R (3*C+2)
  have hh : 3*C+2 ≤ B := le_max_right _ _
  have hb : 1 < B := by linarith
  refine ⟨B+1,by linarith [show R ≤ B from le_max_left _ _],?_⟩
  have hp : 0 < B+1 := by linarith
  filter_upwards [MeridianArc.scale (B+1),open_chart hp,OuterBridge.physical (B+1)]
    with m hs ho hi
  intro p hq hm a ha he
  have hw := TruncatedWake.primary hq
  obtain ⟨hk,hc⟩ := closed_wake_continuum hw
  have ha' : a ∈ ball (0:ℂ) (B+1) := mem_ball_zero_iff.mpr (by linarith)
  have hg : limb p ⊆ plane m '' ball 0 (B+1) := by
    refine crossing hc.isPreconnected ho.1 ho.2
      ⟨_,?_,mem_image_of_mem _ ha'⟩ ?_
    · rw [he,limb,wake_formula hw]
      exact mem_insert _ _
    intro z hz h
    have ht := (hs z a hz.le (by linarith)).1
    rw [he] at ht
    have hn : (m:ℝ) ≤ 2*p := by exact_mod_cast hm
    have hm' : (m:ℝ)^3 ≤ 8*(p:ℝ)^3 := by
      convert pow_le_pow_left₀ (by positivity) hn 3 using 1
      ring
    have hl := mul_le_mul_of_nonneg_right hm' (dist_nonneg (x := plane m z) (y := plane p 0))
    have hd := dist_triangle z a 0
    rw [dist_zero_right,dist_zero_right] at hd
    linarith [hu p hq _ h]
  obtain ⟨L,hL,hk',hc',hl⟩ := pull_patch (isCompact_closedBall _ _) hi.1 hi.2 hk
    hc.isPreconnected (hg.trans (image_mono ball_subset_closedBall))
  have hin (x : ℂ) (hx : ‖x‖ ≤ B+1) (hx' : plane m x ∈ limb p) : x ∈ L := by
    unfold limb at hx'
    rw [← hl] at hx'
    obtain ⟨z,hz,hz'⟩ := hx'
    rwa [← hi.1 (hL hz) (mem_closedBall_zero_iff.mpr hx) hz']
  refine ⟨L,hk',hc',hin _ (by linarith) ?_,
    fun x hx => hin _ (by linarith [show R ≤ B from le_max_left _ _]),?_⟩
  · rw [he,limb,wake_formula hw]
    exact mem_insert _ _
  intro z hz
  have ht : plane m z ∈ limb p := by
    unfold limb
    rw [← hl]
    exact mem_image_of_mem _ hz
  refine ⟨mem_closedBall_zero_iff.mp (hL hz),?_⟩
  apply or_iff_not_imp_left.mpr
  intro hne
  refine ⟨?_,ht⟩
  by_contra! h
  rw [limb,wake_formula hw] at ht
  rcases ht with e|hh'
  · exact hne (hi.1 (hL hz) (ball_subset_closedBall ha') (e.trans he.symm))
  exact wake_misses_cardioid hw (upper_cardioid h) hh'.2

end LeanLibrary.AdjacentArms
