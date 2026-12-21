module

public import LeanLibrary.ComplexDynamics.ExteriorBranch.Result
public import LeanLibrary.ComplexDynamics.ExteriorStep.Result

/-! The wedge estimate for the cubic rational model. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingWedge

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ}

/-- The factor 2 is the norm of the supporting linear forms. -/
theorem clear_pullback {a b d R : ℝ} (hz : clear b z)
    (he : ‖z-w-↑d‖ ≤ R) (hd : b + 2*R ≤ a+d) : clear a w := by
  have hw := wedge_norm (w+↑d-z)
  rw [sub_re,add_re,ofReal_re,sub_im,add_im,ofReal_im,add_zero] at hw
  have ha : |z.im| ≤ |w.im| + |w.im-z.im| := by
    rw [abs_sub_comm];linarith [abs_sub_abs_le_abs_sub z.im w.im]
  rw [sub_sub,norm_sub_rev] at he
  unfold clear at *
  linarith [mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg 3)]

theorem pole (hw : 21 ≤ w.re) :
    ‖Q w - w - ↑(11.5:ℝ)‖ ≤ 1.53 := by
  have hn := (ExteriorStep.inner_model (show 20.87 ≤ ‖w‖ by
    linarith [Complex.re_le_norm w])).2
  have hd := ExteriorStep.pole_disk (z := w - 3.25) (norm_one (α := ℂ))
    (show (0:ℝ) ≤ 1.5 by norm_num) (by norm_num; linarith)
  norm_num at hd
  rw [show Q w - w - ↑(11.5:ℝ) =
    (Q w - w - 10 - 49/(w-3.25)) + (49/(w-3.25) - 1.5) by push_cast; ring]
  refine le_trans (norm_add_le _ _) ?_
  linarith

theorem clear_model (hz : clear 27 (Q w)) : clear 21 w := by
  rcases lt_or_ge w.re 21 with hw | hw
  · exact lt_of_lt_of_le hw (le_add_of_nonneg_right (by positivity))
  exact clear_pullback hz (pole hw) (by norm_num)

theorem clear_exterior (hu : u ∈ X) : clear 21 (exterior u) := by
  apply clear_model
  rw [exterior_equation (on_base hu)]
  exact hu.2.2.1

theorem step_maps (hφ : IsNormalizer φ) : MapsTo (step φ) X X :=
  fun _ hu => conditional_step hφ hu (clear_exterior hu)

end LeanLibrary.RepellingWedge
