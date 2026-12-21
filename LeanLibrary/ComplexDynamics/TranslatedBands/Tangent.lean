module

public import LeanLibrary.ComplexDynamics.TranslatedBands.Shifts

/-! TranslatedBands — Tangent. -/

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

def rad (r : ℝ) := min (targetR r / 2) ((lossR r)⁻¹/2)

def diskAt (j : ℤ) (t : ℝ) := ball ((j:ℂ)-t*I) t

theorem rad_pos (hr : 0 < r) : 0 < rad r :=
  lt_min (half_pos (target_pos hr)) (half_pos (inv_pos.mpr (loss_pos hr)))

theorem disk_at (hr : 0 < r) (hz : z ∈ diskAt j (rad r)) :
    z-j ∈ ball (0:ℂ) (targetR r) ∧ Deep r (z-j) := by
  let t := rad r
  let x := z-(j:ℂ)
  have ht : 0 < t := rad_pos hr
  have he : ‖x+t*I‖ < t := by
    rw [diskAt,mem_ball,dist_eq_norm,sub_sub_eq_add_sub] at hz
    unfold x t
    rwa [sub_add_eq_add_sub]
  have h₁ : t ≤ targetR r/2 := min_le_left _ _
  have h₂ : t ≤ (lossR r)⁻¹/2 := min_le_right _ _
  constructor
  · have hu := norm_sub_le (x+t*I) (t*I)
    rw [add_sub_cancel_right,norm_mul,Complex.norm_of_nonneg ht.le,norm_I,mul_one] at hu
    exact mem_ball_zero_iff.mpr (by change ‖x‖ < _;linarith)
  have hs : ‖x+t*I‖^2 < t^2 := pow_lt_pow_left₀ he (norm_nonneg _) (by decide)
  have hx : ‖x‖^2 + 2*t*x.im < 0 := by
    rw [← normSq_eq_norm_sq,normSq_apply] at hs ⊢
    simp at hs
    linarith
  have hk : 2*t*lossR r ≤ 1 := by
    apply (le_div_iff₀ (loss_pos hr)).mp
    rw [one_div]
    linarith
  change x.im < -(lossR r * ‖x‖^2)
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 2*t)).mp
  nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg ‖x‖)]

end LeanLibrary.TranslatedBands
