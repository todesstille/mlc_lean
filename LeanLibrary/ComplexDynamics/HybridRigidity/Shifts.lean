module

public import LeanLibrary.ComplexDynamics.HybridRigidity.Rotation

/-! The aligned comparison moves each exterior point by bounded hyperbolic distance. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HybridRigidity

open Complex Function Set Filter Metric Topology Polynomial
open scoped Topology Polynomial
open LeanLibrary.DiskRadical LeanLibrary.ExteriorRiemannMap LeanLibrary.OuterCoordinates
open LeanLibrary.InvertedExterior LeanLibrary.OuterBands
open LeanLibrary.ExteriorCollar LeanLibrary.InvariantScale LeanLibrary.ExteriorRescaling

variable {a u : ℂ} {d : ℕ} {T : ℝ} {j A : ℂ → ℂ}

theorem shift_compact (ha : ‖a‖ = 1) (hu : ‖u‖ = 1) (hd : 2 ≤ d) (ht : 0 < T)
    (hj : MapsTo j (collar T) puncturedBall) (hc : ContinuousOn A (collar T))
    (hr : ∀ z ∈ collar T, Complex.exp (A z) = j z / (u*z))
    (he : ∀ z ∈ collar (T/d), A (a*z^d) = d * A z) :
    ∃ S : Set ℂ, IsCompact S ∧ S ⊆ rightPlane ∧
      ∀ z ∈ collar (T/2), relativeShift A z ∈ S ∧ rescaledArg (u*z) (relativeShift A z) = j z := by
  have hd' : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have dp : (0:ℝ) < d := by linarith
  have hc' : ContinuousOn (relativeShift A) (collar T) := by
    have hh : ContinuousOn (fun z => (depth z : ℂ)) (collar T) :=
      Complex.continuous_ofReal.comp_continuousOn (depth_continuous.mono (fun _ hz => hz.1))
    exact continuousOn_const.sub (hc.div hh (fun z hz =>
      Complex.ofReal_ne_zero.mpr (depth_pos hz.1).ne'))
  have idn (z : ℂ) (hz : z ∈ collar T) : rescaledArg (u*z) (relativeShift A z) = j z := by
    have hn : (depth z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (depth_pos hz.1).ne'
    have hdz : depth (u*z) = depth z := by rw [depth,norm_mul,hu,one_mul]; rfl
    have he' : (depth z : ℂ) * (1 - relativeShift A z) = A z := by
      rw [relativeShift,sub_sub_cancel,mul_div_cancel₀ _ hn]
    rw [rescaledArg,hdz,he',hr z hz,mul_div_cancel₀ _ (disk_ne (rotate_disk hu hz.1))]
  have pos (z : ℂ) (hz : z ∈ collar T) : relativeShift A z ∈ rightPlane := by
    have hm := disk_lt (hj hz)
    rw [← idn z hz,arg_radius (rotate_disk hu hz.1),Real.exp_lt_one_iff,neg_lt_zero] at hm
    exact pos_of_mul_pos_right hm (depth_pos (rotate_disk hu hz.1)).le
  let l := T/2/d
  have lp : 0 < l := div_pos (half_pos ht) dp
  let B := {z : ℂ | Real.exp (-(T/2)) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp (-l)}
  have hb : IsCompact B :=
    (isCompact_closedBall (0:ℂ) _).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
  have hi : B ⊆ collar T := by
    intro z hz
    have hn : z ∈ puncturedBall :=
      ⟨mem_ball_zero_iff.mpr (hz.2.trans_lt (Real.exp_lt_one_iff.mpr (by linarith))),
        norm_pos_iff.mp ((Real.exp_pos _).trans_le hz.1)⟩
    have hl := hz.1
    rw [depth_radius hn,Real.exp_le_exp] at hl
    exact ⟨hn,by linarith⟩
  let S := relativeShift A '' B
  have step (n : ℕ) (z : ℂ) (hz : z ∈ collar (T/2)) (hn : l ≤ (d:ℝ)^n * depth z) :
      relativeShift A z ∈ S := by
    induction n generalizing z with
    | zero =>
      simp only [pow_zero,one_mul] at hn
      refine mem_image_of_mem _ (show z ∈ B from ?_)
      change Real.exp _ ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp _
      rw [depth_radius hz.1,Real.exp_le_exp,Real.exp_le_exp]
      exact ⟨neg_le_neg hz.2.le,neg_le_neg hn⟩
    | succ n ih =>
      by_cases hl : l ≤ depth z
      · refine mem_image_of_mem _ (show z ∈ B from ?_)
        change Real.exp _ ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp _
        rw [depth_radius hz.1,Real.exp_le_exp,Real.exp_le_exp]
        exact ⟨neg_le_neg hz.2.le,neg_le_neg hl⟩
      have hh := rot_step ha hd (show z ∈ collar (T/2/d) from ⟨hz.1,lt_of_not_ge hl⟩)
      have hdv : z ∈ collar (T/d) :=
        ⟨hz.1,(lt_of_not_ge hl).trans (div_lt_div_of_pos_right (half_lt_self ht) dp)⟩
      have hs : relativeShift A (a*z^d) = relativeShift A z := by
        have hne : (d:ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
        rw [relativeShift,relativeShift,he _ hdv,depth_rot ha,Complex.ofReal_mul,
          Complex.ofReal_natCast,mul_div_mul_left _ _ hne]
      rw [← hs]
      exact ih _ hh (by rw [depth_rot ha,← mul_assoc,← pow_succ];exact hn)
  refine ⟨S,hb.image_of_continuousOn (hc'.mono hi),?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact pos z (hi hz)
  · intro z hz
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (l / depth z) hd'
    exact ⟨step n z hz ((div_lt_iff₀ (depth_pos hz.1)).mp hn).le,
      idn z ⟨hz.1,hz.2.trans (half_lt_self ht)⟩⟩

end LeanLibrary.HybridRigidity
