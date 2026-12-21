module

public import LeanLibrary.ComplexDynamics.RegularOrbit.Regular

/-! Uniform univalence and inverse neighborhoods centered along the closed petal. -/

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

variable {x y u : ℂ}

/-- The radius does not depend on the height, the base map, or the step. -/
def rad : ℝ := 1/20000000

theorem rad_pos : 0 < rad := by norm_num [rad]

theorem origin (hf : f ∈ baseClass) : Safe f 0 :=
  ⟨by norm_num,by rw [(base_data hf).tangent];norm_num⟩

theorem Safe.near (hx : Safe f x) (hz : z ∈ ball x rad) : ‖z‖ ≤ 1/5 := by
  rw [mem_ball,dist_eq_norm,rad] at hz
  linarith [hx.small,norm_le_norm_sub_add z x]

theorem Safe.analytic (hx : Safe f x) (hf : f ∈ baseClass) :
    AnalyticOnNhd ℂ f (ball x rad) := fun _ hz =>
  (base_data hf).analytic _ (mem_ball_zero_iff.mpr (by linarith [hx.near hz]))

theorem Safe.variation (hx : Safe f x) (hf : f ∈ baseClass) (hz : z ∈ ball x rad) :
    ‖deriv f z - deriv f x‖ ≤ 1/100 := by
  have ha := (base_data hf).analytic
  have hm := slope_variation ha (fun _ hw => second_bound ha
    (fun _ hv => ((base_data hf).bounded _ hv).trans (by norm_num)) hw)
    (mem_closedBall_zero_iff.mpr (show ‖x‖ ≤ 1/4 by linarith [hx.small]))
    (mem_closedBall_zero_iff.mpr (show ‖z‖ ≤ 1/4 by linarith [hx.near hz]))
  rw [mem_ball,dist_eq_norm,rad] at hz
  linarith

theorem Safe.separation (hx : Safe f x) (hf : f ∈ baseClass)
    (hz : z ∈ ball x rad) (hw : w ∈ ball x rad) :
    ‖z-w‖ ≤ 25*‖f z - f w‖ := by
  let G (u : ℂ) := f u - deriv f x * u
  have hd (u : ℂ) (hu : u ∈ ball x rad) :
      HasDerivAt G (deriv f u - deriv f x) u :=
    (hx.analytic hf u hu).differentiableAt.hasDerivAt.fun_sub (hasDerivAt_const_mul _)
  have he := (convex_ball x rad).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hd u hu).hasDerivWithinAt) (fun _ hu => hx.variation hf hu) hw hz
  have hv : G z - G w = (f z - f w) - deriv f x * (z-w) := by unfold G;ring
  rw [hv,norm_sub_rev] at he
  have ht := norm_sub_norm_le (deriv f x * (z-w)) (f z-f w)
  rw [norm_mul] at ht
  linarith [mul_le_mul_of_nonneg_right hx.regular (norm_nonneg (z-w))]

theorem Safe.disk (hx : Safe f x) (hf : f ∈ baseClass) : Disk f x rad := by
  refine ⟨rad_pos,hx.analytic hf,?_⟩
  intro z hz w hw he
  have hu := hx.separation hf hz hw
  rw [he,sub_self,norm_zero,mul_zero] at hu
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hu)

open LeanLibrary.AbelDistortion

theorem Safe.cover (hx : Safe f x) (hf : f ∈ baseClass) :
    ball (f x) (rad/80) ⊆ f '' ball x rad := by
  intro y hy
  rw [mem_ball,dist_eq_norm] at hy
  have hr := rad_pos
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (hx.disk hf).regular
  have ht : (y-f x)/((rad:ℂ)*deriv f x) ∈ ball (0:ℂ) (1/4) := by
    rw [mem_ball_zero_iff,norm_div,div_lt_iff₀ (norm_pos_iff.mpr hn),norm_mul,norm_real,
      Real.norm_eq_abs,abs_of_pos hr]
    linarith [mul_le_mul_of_nonneg_left hx.regular hr.le]
  obtain ⟨v,hv,he⟩ := Complex.ball_one_fourth_subset_image_of_isSchlicht (hx.disk hf).schlicht ht
  exact ⟨_,(rescale_maps (w := x) hr).1 hv,sub_left_inj.mp ((div_left_inj₀ hn).mp he)⟩

def branch (f : ℂ → ℂ) (x : ℂ) := invFunOn f (ball x rad)

theorem Safe.solve (hx : Safe f x) (hf : f ∈ baseClass) (hy : y ∈ ball (f x) (rad/80)) :
    branch f x y ∈ ball x rad ∧ f (branch f x y) = y ∧
    ‖branch f x y - x‖ ≤ 25*‖y - f x‖ := by
  obtain ⟨hm,he⟩ := invFunOn_pos (hx.cover hf hy)
  refine ⟨hm,he,?_⟩
  have hd := hx.separation hf hm (mem_ball_self rad_pos)
  rw [he] at hd
  exact hd

theorem Safe.inverse (hx : Safe f x) (hf : f ∈ baseClass) :
    AnalyticOnNhd ℂ (branch f x) (ball (f x) (rad/80)) := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := hx.cover hf hy
  have ha := hx.analytic hf _ hz
  have hi := (hx.disk hf).injective
  have hd := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).mp
    ⟨_,isOpen_ball.mem_nhds hz,hi⟩
  have he : (id : ℂ → ℂ) =ᶠ[𝓝 z] branch f x ∘ f :=
    (show ∀ᶠ u in 𝓝 z, u ∈ ball x rad from isOpen_ball.mem_nhds hz).mono
      fun _ hu => (hi.leftInvOn_invFunOn hu).symm
  exact (analyticAt_comp_iff_of_deriv_ne_zero ha hd).mp (analyticAt_id.congr he)

end LeanLibrary.RegularOrbit
