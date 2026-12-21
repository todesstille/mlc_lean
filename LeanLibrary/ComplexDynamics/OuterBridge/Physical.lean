module

public import LeanLibrary.ComplexDynamics.OuterBridge.Arms

/-! OuterBridge — Physical. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OuterBridge

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain


open LeanLibrary.CriticalShot LeanLibrary.MovingPhase LeanLibrary.LiftedFamily
open LeanLibrary.HyperbolicComponents LeanLibrary.Tuning
open LeanLibrary.TrappedReturn LeanLibrary.ExteriorLogarithm LeanLibrary.CardioidPortrait
open LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge LeanLibrary.SheetEscape
open LeanLibrary.QuadraticShot LeanLibrary.PhaseWindow
open LeanLibrary.PhaseTargets LeanLibrary.TransitArcs
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

def plane (N : ℕ) (t : ℂ) := param (angle N t)

theorem upper (h₁ : B < (N:ℝ)) (ht : ‖t‖ ≤ B) (ha : ‖angle N t‖ < 1/10) :
    0 < (turn (angle N t)).im ∧ Complex.log (turn (angle N t)) = kappa * angle N t := by
  have hr : 0 < ((N:ℂ)-t).re := by
    rw [sub_re,natCast_re];linarith [re_le_norm t]
  have hp : 0 < (angle N t).re := by
    rw [angle,inv_re]
    exact div_pos hr (normSq_pos.mpr (norm_pos_iff.mp (hr.trans_le (re_le_norm _))))
  have h : 0 < (kappa*angle N t).im := by
    simp [kappa,mul_im];positivity
  have hh : (kappa*angle N t).im < Real.pi := by
    apply lt_of_le_of_lt (im_le_norm _)
    rw [norm_mul]
    nlinarith [kappa_size.2.1,norm_nonneg (angle N t),Real.pi_gt_three]
  refine ⟨?_,Complex.log_exp (by linarith) hh.le⟩
  rw [turn,Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h hh)

theorem physical (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, InjOn (plane N) (closedBall 0 B) ∧
      ContinuousOn (plane N) (closedBall 0 B) := by
  filter_upwards [angle_small B (by norm_num : (0:ℝ) < 1/10),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop B)] with N h hN
  constructor
  · intro x hx y hy he
    obtain ⟨h₁,hx'⟩ := upper hN (mem_closedBall_zero_iff.mp hx) (mem_ball_zero_iff.mp (h x hx).1)
    obtain ⟨h₂,hy'⟩ := upper hN (mem_closedBall_zero_iff.mp hy) (mem_ball_zero_iff.mp (h y hy).1)
    have hh : (turn (angle N x)-turn (angle N y)) *
        (turn (angle N x)+turn (angle N y)-2) = 0 := by
      unfold plane param cardioidParam at he
      linear_combination -4*he
    rcases mul_eq_zero.mp hh with hl|hl
    · rw [← sub_eq_zero.mp hl,hx'] at hy'
      exact sub_right_inj.mp (inv_injective (mul_left_cancel₀ kappa_size.2.2 hy'))
    have hi := congrArg Complex.im (sub_eq_zero.mp hl)
    simp only [add_im,show (2:ℂ).im = 0 by norm_num] at hi
    linarith
  intro t ht
  have hc := (h t ht).2.continuousAt
  unfold plane param cardioidParam turn
  apply ContinuousAt.continuousWithinAt
  fun_prop

end LeanLibrary.OuterBridge
