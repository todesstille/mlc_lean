module

public import LeanLibrary.ComplexDynamics.DeckTransit.Disk

/-! Large image disks near the right end, uniform in the starting height. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DeckTransit

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

variable (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)

include p hn in
theorem right_disk (hw : w ∈ strip)
    (hl : r ≤ z.re) (hu : z.re+r ≤ N+1) (hr : 8*tolerance ≤ r)
    (he : ‖z-w-a⁻¹‖ ≤ 10000*r) (ht : ‖z-w‖+r ≤ 6*‖a⁻¹‖) :
    ball (W w+(z-w)) (r/2) ⊆ extended h a W N '' ball z r := by
  have hp := wide_disk hl hu
  have ha := p.wide_analytic hn
  have hi : InjOn (extended h a W N) (ball z r) := by
    intro x hx y hy e
    apply p.wide_unique hn (hp (ball_subset_closedBall hx)) (hp (ball_subset_closedBall hy))
    rw [projected,comp_apply,comp_apply,e]
  apply covers (ha.mono hp) hi (by linarith [tolerance_pos])
  intro t hh
  have hd := mem_closedBall.mp hh
  rw [dist_eq_norm] at hd
  have he' : ‖t-w-a⁻¹‖ ≤ 10001*r := by
    have hu := norm_add_le (t-z) (z-w-a⁻¹)
    rw [show t-z+(z-w-a⁻¹)=t-w-a⁻¹ by ring] at hu;linarith
  have hh' : |t.im-w.im| * ‖a‖ ≤ 6 := by
    have hu := norm_add_le (t-z) (z-w)
    rw [show t-z+(z-w)=t-w by ring] at hu
    have hv := abs_im_le_norm (t-w)
    rw [sub_im] at hv
    have h := mul_le_mul_of_nonneg_right (show |t.im-w.im| ≤ 6*‖a⁻¹‖ by linarith)
      (norm_nonneg a)
    rwa [norm_inv,mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr p.control.input.nonzero),
      mul_one] at h
  rw [show W w+(z-w)+(t-z) = W w+(t-w) by ring]
  linarith [affine p hn (hp hh) hw hh',tolerance_pos]

include p hn in
/-- The input d can include a bounded complex error in the inverse depth.
No absolute bound on the height of w occurs. -/
theorem realize (hw : w ∈ strip) (hr : 8*tolerance+4 ≤ r)
    (hN : a⁻¹.re ≤ N+r) (ht : 10000*r ≤ a⁻¹.re)
    (hd : 3*r ≤ v.re) (hv : ‖v‖ ≤ 5000*r) :
    ∃ z ∈ wide N, extended h a W N z = W w + a⁻¹ - v ∧
      ‖z-(w+a⁻¹-v)‖ < r ∧ a⁻¹.re-5002*r ≤ z.re ∧ z.re ≤ a⁻¹.re-r := by
  let c := w+a⁻¹-v
  have hh := abs_le.mp (re_strip hw)
  have hc : c.re = w.re+a⁻¹.re-v.re := by simp [c]
  have h₁ : r ≤ c.re := by linarith [Complex.re_le_norm v,hh.1,tolerance_pos]
  have h₂ : c.re+r ≤ N+1 := by linarith [hh.2,tolerance_pos]
  have h₃ : ‖c-w-a⁻¹‖ ≤ 10000*r := by
    rw [show c-w-a⁻¹ = -v by unfold c;ring,norm_neg]
    linarith [tolerance_pos]
  have h₄ : ‖c-w‖+r ≤ 6*‖a⁻¹‖ := by
    rw [show c-w=a⁻¹-v by unfold c;ring]
    linarith [norm_sub_le a⁻¹ v,Complex.re_le_norm a⁻¹,tolerance_pos]
  have ht' := right_disk p hn hw h₁ h₂ (by linarith : 8*tolerance ≤ r) h₃ h₄
  obtain ⟨z,hz,he⟩ := ht' (mem_ball_self (by linarith [tolerance_pos] : 0 < r/2))
  rw [show W w+(c-w)=W w+a⁻¹-v by unfold c;ring] at he
  have h := mem_ball.mp hz
  rw [dist_eq_norm] at h
  have hh' := abs_le.mp ((abs_re_le_norm _).trans h.le)
  rw [sub_re] at hh'
  exact ⟨z,wide_disk h₁ h₂ (ball_subset_closedBall hz),he,h,
    by linarith [hh.1,hh'.1,Complex.re_le_norm v,tolerance_pos],
    by linarith [hh.2,hh'.2,tolerance_pos]⟩

end LeanLibrary.DeckTransit
