module

public import LeanLibrary.ComplexDynamics.LimbSheets.Sky

/-! LimbSheets — Opposite. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LimbSheets

open LeanLibrary.TraceBarrier LeanLibrary.TowerBarrier LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.HighTypeLimb LeanLibrary.LimbTransfer LeanLibrary.RotationSheets LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.SatelliteSector
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {ξ η : ℝ} {k : ℕ} {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

/-- The other fixed-point multiplier is 2−w. This branch is regular even
at w = 0, and joins the upper half-plane at w = 1. -/
def opposite (y t : ℂ) := y + (Complex.log (2-t) - Complex.log (turn y))/kappa

theorem slit_other (hz : z ∈ closedDisk) : 2-z ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  left
  rw [sub_re]
  norm_num
  linarith [(re_le_norm z).trans (mem_closedBall_zero_iff.mp hz)]

theorem opposite_continuous (y : ℂ) (hz : z ∈ closedDisk) : ContinuousAt (opposite y) z := by
  have hh : ContinuousAt (fun z : ℂ => Complex.log (2-z)) z :=
    (differentiableAt_log (slit_other hz)).continuousAt.comp (f := fun z : ℂ => 2-z)
      (continuousAt_const.sub continuousAt_id)
  exact continuousAt_const.add ((hh.sub continuousAt_const).div_const _)

theorem opposite_turn (y : ℂ) (hz : z ∈ closedDisk) : turn (opposite y z) = 2-z := by
  have hn : turn y ≠ 0 := exp_ne_zero _
  rw [turn,opposite,mul_add,mul_div_cancel₀ _ kappa_size.2.2,exp_add,
    exp_sub,exp_log (slitPlane_ne_zero (slit_other hz)),exp_log hn,← turn]
  field_simp

theorem opposite_param (y : ℂ) (hz : z ∈ closedDisk) :
    param (opposite y z) = cardioidParam z := by
  rw [param,opposite_turn y hz]
  unfold cardioidParam;ring

theorem upper_of_small (ht : turn y ∈ closedDisk) : 0 ≤ y.im := by
  rw [closedDisk,mem_closedBall,dist_zero_right,turn,norm_exp,Real.exp_le_one_iff] at ht
  simp [kappa] at ht
  exact nonneg_of_mul_nonneg_right ht (by positivity)

theorem choice (he : cardioidParam w = param y) : turn y = w ∨ turn y = 2-w := by
  have hh : (turn y-w)*(turn y-(2-w)) = 0 := by
    unfold param cardioidParam at he
    linear_combination 4*he
  exact (mul_eq_zero.mp hh).imp sub_eq_zero.mp sub_eq_zero.mp

end LeanLibrary.LimbSheets
