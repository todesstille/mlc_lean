module

public import LeanLibrary.ComplexDynamics.LiftDrift.Pair

/-! Control of the logarithmic primitive on a short step away from its cut. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftDrift

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.LiftSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {v b : ℂ}

def clear (w : ℂ) : Prop := 2 < w.re ∨ 2 < |w.im|

theorem clear.disk (hc : clear w) : closedBall w 2 ⊆ slitPlane := by
  intro z hz
  have he := mem_closedBall.mp hz
  rw [dist_eq_norm] at he
  rw [mem_slitPlane_iff]
  rcases hc with hw|hw
  · have hu := (abs_re_le_norm (z-w)).trans he
    rw [sub_re,abs_le] at hu
    exact .inl (by linarith)
  · right
    intro hn
    have hu := (abs_im_le_norm (z-w)).trans he
    rw [sub_im,hn,zero_sub,abs_neg] at hu
    exact hw.not_ge hu

theorem inv_change (hw : 4 ≤ ‖w‖) (hz : z ∈ closedBall w 2) :
    ‖z⁻¹-w⁻¹‖ ≤ 4*(‖w‖⁻¹)^2 := by
  have he := mem_closedBall.mp hz
  rw [dist_comm,dist_eq_norm] at he
  have hl : ‖w‖/2 ≤ ‖z‖ := by linarith [norm_sub_norm_le w z]
  have hw' : 0 < ‖w‖ := by linarith
  have hz' : 0 < ‖z‖ := by linarith
  rw [inv_sub_inv (norm_pos_iff.mp hz') (norm_pos_iff.mp hw'),norm_div,norm_mul]
  refine (div_le_div₀ (by norm_num : (0:ℝ) ≤ 2) he (by positivity : 0 < ‖w‖/2 * ‖w‖)
    (mul_le_mul_of_nonneg_right hl hw'.le)).trans ?_
  exact le_of_eq (by field_simp; ring)

theorem log_error (hc : clear w) (hw : 4 ≤ ‖w‖) (hv : ‖v‖ ≤ 2) :
    ‖Complex.log (w+v) - Complex.log w - v/w‖ ≤ 8*(‖w‖⁻¹)^2 := by
  let f := fun u => Complex.log u - w⁻¹*u
  have he (u : ℂ) (hu : u ∈ closedBall w 2) : HasDerivAt f (u⁻¹-w⁻¹) u :=
    (Complex.hasDerivAt_log (hc.disk hu)).fun_sub (hasDerivAt_const_mul _)
  have hz : w+v ∈ closedBall w 2 := by rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  have hb := (convex_closedBall w 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (he u hu).hasDerivWithinAt) (fun u hu => inv_change hw hu)
    (mem_closedBall_self (by norm_num)) hz
  rw [show Complex.log (w+v) - Complex.log w - v/w = f (w+v) - f w by unfold f; ring]
  rw [add_sub_cancel_left] at hb
  exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg (‖w‖⁻¹))])

def time (b a w : ℂ) := w - b*(Complex.log w + Complex.log (a⁻¹-w) - Complex.log a⁻¹)

theorem time_local (hc : clear w) (hc' : clear (a⁻¹-w)) (hw : 4 ≤ ‖w‖) (hw' : 4 ≤ ‖w-a⁻¹‖)
    (hv : ‖v‖ ≤ 2) (b : ℂ) :
    ‖time b a (w+v) - time b a w - (v - drift b a w * v)‖ ≤
      ‖b‖ * (8*(‖w‖⁻¹)^2 + 8*(‖w-a⁻¹‖⁻¹)^2) := by
  have he := log_error hc hw hv
  have he' := log_error hc' (by rwa [norm_sub_rev]) (show ‖-v‖ ≤ 2 by rwa [norm_neg])
  rw [norm_sub_rev a⁻¹ w] at he'
  have hu : time b a (w+v) - time b a w - (v - drift b a w * v) =
      -b * ((Complex.log (w+v) - Complex.log w - v/w) +
      (Complex.log (a⁻¹-w + -v) - Complex.log (a⁻¹-w) - (-v)/(a⁻¹-w))) := by
    unfold time drift
    rw [show w-a⁻¹ = -(a⁻¹-w) by ring,show a⁻¹-(w+v) = a⁻¹-w + -v by ring,div_neg]
    ring
  rw [hu,norm_mul,norm_neg]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add he he')) (norm_nonneg _)

end LeanLibrary.LiftDrift
