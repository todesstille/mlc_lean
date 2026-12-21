module

public import LeanLibrary.ComplexDynamics.MarkedCut.Clearance

/-! Relative estimates for the perturbations of the chart and the forward map. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedCut

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.NormalizedTransit
open LeanLibrary.CriticalInverse LeanLibrary.ExteriorStep
open LeanLibrary.RegularOrbit LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {f g j h Y X W Z U V : ℂ → ℂ} {z w a b t x y u v : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

variable {S K : Set ℂ} {r : ℝ}

theorem oscillation (hk : Convex ℝ K) (hr : 0 < r)
    (hi : ∀ z ∈ K, closedBall z r ⊆ S) (ha : AnalyticOnNhd ℂ f S)
    (hb : ∀ z ∈ S, ‖f z‖ ≤ ε) (hx : x ∈ K) (hy : y ∈ K) :
    ‖f x-f y‖ ≤ ε/r * ‖x-y‖ := by
  refine hk.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (ha z (hi z hz (mem_closedBall_self hr.le))).differentiableAt) ?_ hy hx
  intro z hz
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (ha.differentiableOn.diffContOnCl_ball (hi z hz))
    (fun w hw => hb w (hi z hz (sphere_subset_closedBall hw)))

theorem angle_error (hf : f ∈ baseClass) (hb : ‖b-1‖ < allowance)
    (hx : ‖x‖ < 0.172) (hy : ‖y‖ < 0.172) :
    ‖(twist f b x-f x)-(twist f b y-f y)‖ ≤ 300000 * ‖b-1‖ * ‖x-y‖ := by
  let S := closedBall (0:ℂ) 0.19
  let K := closedBall (0:ℂ) 0.172
  let G := fun z => twist f b z - f z
  have hn := norm_le_norm_sub_add b 1
  rw [norm_one] at hn
  have hn' : ‖b‖ ≤ 1.01 := by unfold allowance rad at hb;linarith
  have hi (z) (hz : z ∈ K) : closedBall z 0.01 ⊆ S := by
    intro w hw
    exact mem_closedBall.mpr (by linarith [dist_triangle w z 0,mem_closedBall.mp hw, mem_closedBall.mp hz])
  have hs (z) (hz : z ∈ S) : ‖b*z‖ ≤ 1/5 ∧ ‖z‖ ≤ 1/5 := by
    rw [norm_mul]
    have hu := mem_closedBall_zero_iff.mp hz
    exact ⟨by linarith [mul_le_mul_of_nonneg_right hn' (norm_nonneg z)],by linarith⟩
  have ha : AnalyticOnNhd ℂ G S := by
    intro z hz
    obtain ⟨h1,h2⟩ := hs z hz
    have hc := (base_data hf).analytic
    exact ((hc (b*z) (mem_ball_zero_iff.mpr (by linarith))).comp
      (f := fun z => b*z) (analyticAt_const.mul analyticAt_id)).sub
        (hc z (mem_ball_zero_iff.mpr (by linarith)))
  have ht (z) (hz : z ∈ S) : ‖G z‖ ≤ 3000 * ‖b-1‖ := by
    obtain ⟨h1,h2⟩ := hs z hz
    apply (uniform_lipschitz hf h1 h2).trans
    rw [show b*z-z = (b-1)*z by ring,norm_mul]
    linarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg (b-1)),norm_nonneg (b-1)]
  have he := oscillation (convex_closedBall _ _) (by norm_num : (0:ℝ) < 0.01) hi ha ht
    (mem_closedBall_zero_iff.mpr hx.le) (mem_closedBall_zero_iff.mpr hy.le)
  exact he.trans_eq (by ring)

theorem shifted_band (hB : 3 ≤ B) (hw : w ∈ band B) (hu : w.re ≤ 2) :
    w+1 ∈ band B :=
  ⟨shift_target hw.1,by rw [add_re,one_re];linarith⟩

theorem two_band (hB : 3 ≤ B) : (2:ℂ) ∈ band B := by
  constructor
  · norm_num [target]
  · norm_num;linarith

theorem chart_error (hB : 3 ≤ B) (hU : Normalized f a B U) (hZ : Parametrization f Z)
    (hc : ∀ z ∈ band B, ‖U z-Z z‖ < ε) (hw : w ∈ band B) (hu : w.re ≤ 2) :
    ‖(U (w+1)-Z (w+1))-(U 2-Z 2)‖ ≤ 8*ε*min (1/4) ‖w-1‖ := by
  have hk := two_band hB
  have hl := shifted_band hB hw hu
  rcases le_total ‖w-1‖ (1/4) with hw'|hw'
  · rw [min_eq_right hw']
    have hi (z : ℂ) (hz : z ∈ closedBall (2:ℂ) (1/4)) : closedBall z (1/4) ⊆ band B := by
      intro y hy
      have hh := dist_triangle y z 2
      have hl' : ‖y-2‖ ≤ 1/2 := by rw [← dist_eq_norm];linarith [mem_closedBall.mp hy,mem_closedBall.mp hz]
      have hv := (abs_le.mp ((abs_re_le_norm _).trans hl'))
      rw [sub_re] at hv
      norm_num at hv
      exact ⟨show 1 ≤ y.re by linarith,by linarith⟩
    have ha : AnalyticOnNhd ℂ (fun z => U z-Z z) (band B) :=
      fun z hz => (hU.analytic _ hz).sub (hZ.analytic _ hz.1)
    have hv : w+1-2 = w-1 := by ring
    have hm : w+1 ∈ closedBall (2:ℂ) (1/4) := by rwa [mem_closedBall,dist_eq_norm,hv]
    have he := oscillation (convex_closedBall _ _) (by norm_num : (0:ℝ) < 1/4)
      hi ha (fun _ hz => (hc _ hz).le) hm (mem_closedBall_self (by norm_num))
    rw [hv] at he
    linarith [mul_nonneg ((norm_nonneg _).trans (hc _ hk).le) (norm_nonneg (w-1))]
  · rw [min_eq_left hw']
    refine (norm_sub_le _ _).trans ?_
    linarith [hc _ hk,hc _ hl]

end LeanLibrary.MarkedCut
