module

public import LeanLibrary.ComplexDynamics.ContinuousZeroTurns.Result

/-! Part I §4. Crossing a rectangle by lifting a logarithm. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CrossingIntervals

open Complex Function Set Filter Metric Topology

variable {x y u v s t : ℝ} {D B : ℝ → ℂ}

/-- Compare any lift with a principal argument on an edge, allowing a
fixed nonzero multiplier for the choice of branch cut. -/
theorem edge {c : ℂ} (h : x ≤ y) (hd : ContinuousOn D (Icc x y))
    (hb : ContinuousOn B (Icc x y)) (he : ∀ s ∈ Icc x y, D s = c*exp (B s))
    (hs : ∀ s ∈ Icc x y, D s ∈ slitPlane) :
    (B x).im - arg (D x) = (B y).im - arg (D y) := by
  have hc := (hd.clog hs).sub hb
  have hi : ∀ s ∈ Icc x y, exp (log (D s) - B s) = c := by
    intro s hh
    rw [exp_sub,exp_log (slitPlane_ne_zero (hs s hh)),he s hh,mul_div_cancel_right₀ _ (exp_ne_zero _)]
  have hj := Complex.isCoveringMap_exp.constOn_of_comp isPreconnected_Icc hc
    (fun s ht t hu => Subtype.ext ((hi s ht).trans (hi t hu).symm))
    (left_mem_Icc.mpr h) (right_mem_Icc.mpr h)
  have hk := congrArg Complex.im hj
  change (log (D x) - B x).im = (log (D y) - B y).im at hk
  simp only [sub_im,log_im] at hk
  linarith

theorem square {A L : ℝ × ℝ → ℂ} (hh : x ≤ y) (hv : u ≤ v)
    (ha : Continuous A) (hl : Continuous L) (he : ∀ p, exp (L p) = A p)
    (h₁ : ∀ t ∈ Icc u v, (A (x,t)).re < 0 ∧ 0 < (A (y,t)).re)
    (h₂ : ∀ s ∈ Icc x y, (A (s,u)).im < 0 ∧ 0 < (A (s,v)).im) : False := by
  have hd (t) (hs : ∀ s ∈ Icc x y, (A (s,t)).im ≠ 0) :
      (L (x,t)).im-arg (A (x,t)) = (L (y,t)).im-arg (A (y,t)) :=
    edge (c := 1) (D := fun s => A (s,t)) (B := fun s => L (s,t)) hh
      (by fun_prop) (by fun_prop) (fun s _ => by rw [he,one_mul])
      (fun s hi => mem_slitPlane_iff.mpr (Or.inr (hs s hi)))
  have hb := hd u (fun s hs => (h₂ s hs).1.ne)
  have ht := hd v (fun s hs => (h₂ s hs).2.ne')
  have hr := edge (c := 1) (D := fun t => A (y,t)) (B := fun t => L (y,t)) hv
    (by fun_prop) (by fun_prop) (fun t _ => by rw [he,one_mul])
    (fun t hi => mem_slitPlane_iff.mpr (Or.inl (h₁ t hi).2))
  have hl' := edge (c := -1) (D := fun t => -A (x,t)) (B := fun t => L (x,t)) hv
    (by fun_prop) (by fun_prop) (fun t _ => by rw [he,neg_one_mul])
    (fun t hi => mem_slitPlane_iff.mpr (Or.inl (by rw [neg_re]; exact neg_pos.mpr (h₁ t hi).1)))
  have hx := h₂ x (left_mem_Icc.mpr hh)
  rw [arg_neg_eq_arg_add_pi_of_im_neg hx.1,arg_neg_eq_arg_sub_pi_of_im_pos hx.2] at hl'
  linarith [Real.pi_pos]

end LeanLibrary.CrossingIntervals
