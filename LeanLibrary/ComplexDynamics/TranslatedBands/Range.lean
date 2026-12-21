module

public import LeanLibrary.ComplexDynamics.TranslatedBands.Exclusion

/-! TranslatedBands — Range. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TranslatedBands

open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.BoundedTransfer LeanLibrary.TowerBarrier LeanLibrary.LimbSheets LeanLibrary.SatelliteNesting LeanLibrary.ChildInWake LeanLibrary.ReturnAltitude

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


variable {W : List ℤ} {j : ℤ}
variable {E : ∀ i, LevelSector (chainPeriod ang) mH ang roots i}

theorem central_input (b₀ : Setup C l μ r K) (hm : K + δ < |(m:ℝ)|)
    (hz : ‖z‖ ≤ δ) : fraction m z ∈ ball (0:ℂ) (targetR r) := by
  have he := norm_sub_norm_le (m:ℂ) z
  rw [norm_intCast] at he
  have hr := target_pos b₀.regime.1.pos
  have hu : (targetR r)⁻¹ < ‖(m:ℂ)-z‖ := by rw [← one_div];linarith [b₀.fits]
  rw [mem_ball_zero_iff,fraction,norm_inv,inv_lt_comm₀ (lt_trans (by positivity) hu) hr]
  exact hu

theorem central_angle (b₀ : Setup C l μ r K) (hl : LargeList K L)
    (hw : Valid W) (hm : K+1 < |(m:ℝ)|) :
    offset (L ++ m::W) ∈ ball (0:ℂ) (targetR r) := by
  have hx : ‖offset W‖ ≤ 1 := (mem_ball_zero_iff.mp (center_inside hw)).le
  have hh := central_input b₀ hm hx
  rw [← at_tail,BlockWindow.window,comp_apply]
  cases L with
  | nil => exact hh
  | cons j L =>
    exact fraction_range b₀.large (target_pos b₀.regime.1.pos) b₀.fits hl
      (range_one b₀.regime.1 hh)

theorem shift_large (hm : K + δ < |(m:ℝ)|) (hj : |(j:ℝ)| ≤ δ) :
    K < |((m-j:ℤ):ℝ)| := by
  rw [Int.cast_sub]
  linarith [abs_sub_abs_le_abs_sub (m:ℝ) j]

end LeanLibrary.TranslatedBands
