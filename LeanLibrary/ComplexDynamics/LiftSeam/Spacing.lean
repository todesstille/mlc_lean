module

public import LeanLibrary.ComplexDynamics.AbelSeam.Result

/-! Weighted disks for the two vertical seams stay away from all the poles. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftSeam

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

/-- The projections for both opposite sectors have the same pole geometry. -/
def sector (a : ℂ) : Prop := a ≠ 0 ∧ |a.im| ≤ |a.re|

theorem sector.inverse (ha : sector a) : |a⁻¹.im| ≤ |a⁻¹.re| := by
  rw [inv_im,inv_re,abs_div,abs_div,abs_neg]
  exact div_le_div_of_nonneg_right ha.2 (abs_nonneg _)

theorem sector.spacing (ha : sector a) (hr : 0 < R) (hu : ‖a‖ ≤ 1/(4*R)) :
    2*R ≤ |a⁻¹.re| := by
  have hn := norm_pos_iff.mpr ha.1
  have he : 4*R ≤ ‖a⁻¹‖ := by
    rw [norm_inv,← one_div,le_div_iff₀ hn,mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 4*R)).mp hu
  linarith [norm_le_abs_re_add_abs_im a⁻¹,ha.inverse]

theorem sector.pole_slope (ha : sector a) (n : ℤ) :
    |((n:ℂ)/a).im| ≤ |((n:ℂ)/a).re| := by
  simp only [div_eq_mul_inv,mul_re,mul_im,intCast_re,intCast_im,zero_mul,sub_zero,add_zero,abs_mul]
  exact mul_le_mul_of_nonneg_left ha.inverse (abs_nonneg _)

theorem pole_large (a : ℂ) {n : ℤ} (hn : n ≠ 0) : |a⁻¹.re| ≤ |((n:ℂ)/a).re| := by
  simp only [div_eq_mul_inv,mul_re,intCast_re,intCast_im,zero_mul,sub_zero,abs_mul]
  have hi : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  exact le_mul_of_one_le_left (abs_nonneg _) hi

structure Spaced (a : ℂ) (D R : ℝ) : Prop where
  angle : sector a
  size : 0 ≤ D
  offset : 4*(D+2) ≤ |R|
  gap : 2*|R| ≤ |a⁻¹.re|

theorem Spaced.pole (hs : Spaced a D R) (n : ℤ) :
    |R| ≤ |R-((n:ℂ)/a).re| ∧ |((n:ℂ)/a).im| ≤ 2*|R-((n:ℂ)/a).re| := by
  have he : |R| ≤ |R-((n:ℂ)/a).re| := by
    by_cases hn : n = 0
    · simp [hn]
    have hu := abs_sub_abs_le_abs_sub ((n:ℂ)/a).re R
    rw [abs_sub_comm] at hu
    linarith [hs.gap,pole_large a hn]
  have hu := abs_sub_abs_le_abs_sub ((n:ℂ)/a).re R
  rw [abs_sub_comm] at hu
  exact ⟨he,by linarith [hs.angle.pole_slope n]⟩

theorem re_strip (hz : z ∈ strip) : |z.re| ≤ 2 := by
  obtain ⟨hl,hu⟩ := hz
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Spaced.clearance (hs : Spaced a D R) (hz : z ∈ strip) (n : ℤ) :
    D + 1 + weight z/16 < dist ((R:ℂ)+z) ((n:ℂ)/a) := by
  let u := (R:ℂ)+z-(n:ℂ)/a
  have he : |R-((n:ℂ)/a).re| ≤ ‖u‖+2 := by
    have hu : R-((n:ℂ)/a).re = u.re-z.re := by simp [u]; ring
    rw [hu]
    exact (abs_sub _ _).trans (add_le_add (abs_re_le_norm _) (re_strip hz))
  have hi : |z.im| ≤ ‖u‖+|((n:ℂ)/a).im| := by
    have hu : z.im = u.im+((n:ℂ)/a).im := by simp [u]
    conv_lhs => rw [hu]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_im_le_norm _) _)
  rw [dist_eq_norm,weight]
  change _ < ‖u‖
  obtain ⟨h₁,h₂⟩ := hs.pole n
  linarith [hs.size,hs.offset,norm_le_abs_re_add_abs_im z,re_strip hz]

theorem Spaced.safe (hs : Spaced a D R) (hz : z ∈ strip)
    (hw : w ∈ closedBall ((R:ℂ)+z) (weight z/16)) : w ∈ theta a D := by
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (ball_mem_nhds w one_pos) ?_
  intro x hx hbad
  obtain ⟨n,hn⟩ := mem_iUnion.mp hbad
  have hu := dist_triangle ((R:ℂ)+z) w x
  rw [dist_comm _ w,dist_comm w x] at hu
  linarith [dist_triangle ((R:ℂ)+z) x ((n:ℂ)/a),hs.clearance hz n,mem_ball.mp hn,
    mem_ball.mp hx,mem_closedBall.mp hw]

theorem Spaced.buffer (hs : Spaced a D R) (hz : z ∈ strip)
    (hw : w ∈ closedBall ((R:ℂ)+z) (ρ*weight z)) (hr : ρ ≤ 1/32) :
    closedBall w (weight z/32) ⊆ theta a D := by
  intro v hv
  apply hs.safe hz
  apply mem_closedBall.mpr
  exact (dist_triangle v w _).trans (by
    linarith [mem_closedBall.mp hv,mem_closedBall.mp hw,
      mul_le_mul_of_nonneg_right hr (weight_pos z).le])

end LeanLibrary.LiftSeam
