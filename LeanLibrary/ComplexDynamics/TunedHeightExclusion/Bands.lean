module

public import LeanLibrary.ComplexDynamics.TunedHeightExclusion.Impossible

/-! TunedHeightExclusion — Bands. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TunedHeightExclusion

open Function Set Filter Metric Topology Complex
open LeanLibrary.PhysicalFlightMarks LeanLibrary.ScaledHornProjection
open LeanLibrary.MovingFlightMarks LeanLibrary.FlightSelection
open LeanLibrary.FullTurnLift LeanLibrary.LiftedHorn LeanLibrary.OuterBridge
open LeanLibrary.RayClock LeanLibrary.TerminalParameters LeanLibrary.ParameterHeight
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions
variable {n l m M N k : ℕ} {C δ h ρ K D R B t : ℝ} {Y G : ℂ → ℂ → ℂ} {v u e : ℂ}

open LeanLibrary.RootPetal LeanLibrary.HyperbolicComponents
open LeanLibrary.LavaursFibers LeanLibrary.ReturningHalfPlane
variable {S : Set ℂ} {c f g : ℂ → ℂ}

open LeanLibrary.OrbitClockIdentity

open LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily LeanLibrary.CriticalShot
open LeanLibrary.FlightClock LeanLibrary.TurnQuotient
variable {s z : ℂ} {F : ℕ → ℝ → ℂ → ℂ}

open LeanLibrary.SatelliteTimeBound
variable {x w y : ℂ}

open LeanLibrary.ForwardSatelliteTime

open LeanLibrary.ExternalEscape LeanLibrary.PeriodicDirections LeanLibrary.PrimaryRayPeriod
open LeanLibrary.UnitFractionOrbit LeanLibrary.RayDescent LeanLibrary.SuccessiveCharts
open LeanLibrary.TunedRayProximity LeanLibrary.PeriodicParameterPair
variable {i j q d η : ℕ} {a : ℝ}

open LeanLibrary.FiniteRayCuts LeanLibrary.CharacteristicGap

open LeanLibrary.SatelliteResidue

open LeanLibrary.PrimaryFlightWindow

open LeanLibrary.SecondPhysicalWindow

open LeanLibrary.SatelliteReadback

open LeanLibrary.BottcherWindow LeanLibrary.OppositeDepths LeanLibrary.TransitWindow
open LeanLibrary.SmallAngularAccess LeanLibrary.CuspChart
variable {T : Set ℂ} {ε θ : ℝ}

open LeanLibrary.PerturbedRayWindow

open LeanLibrary.MandelbrotUniformization LeanLibrary.ParameterLevels
open LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate
variable {τ α β : ℝ} {r : ℕ}

open LeanLibrary.AngularReadback

open LeanLibrary.Tuning LeanLibrary.ExteriorSector LeanLibrary.SharpSecondCap
variable {σ b' : ℝ} {p : ℕ}

variable {L H A : ℕ}

theorem cover (hl : L ≤ H) (hu : 2^((L+3)*q)*t ≤ 2^η*2^q)
    (hd : (2:ℝ)^η ≤ 2^((H+3)*q)*t) :
    ∃ p ∈ Icc L H, bandHeight q p η t := by
  induction H,hl using Nat.le_induction with
  | base => exact ⟨L,⟨le_rfl,le_rfl⟩,hd,hu⟩
  | succ H hl ih =>
    by_cases h : (2:ℝ)^η ≤ 2^((H+3)*q)*t
    · obtain ⟨p,hp,hp'⟩ := ih h
      exact ⟨p,⟨hp.1,by linarith [hp.2]⟩,hp'⟩
    refine ⟨H+1,⟨by omega,le_rfl⟩,hd,?_⟩
    rw [show (H+1+3)*q = (H+3)*q+q by ring,pow_add,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (not_le.mp h).le (by positivity)

theorem locate (hη : η ≤ 1) (hq : 3 ≤ q) (hl : d+3 ≤ p)
    (hu : 2^(q*p)*t ≤ 2^(q*d)) (hd : 1 ≤ 2^((p+A)*q)*t) :
    ∃ k ∈ Icc (p-(d+3)) (p+A), bandHeight q k η t := by
  refine cover (by omega) ?_ ?_
  · have hh : q*p = q*d + (p-(d+3)+3)*q := by
      rw [mul_comm _ q,← mul_add,show d+(p-(d+3)+3) = p by omega]
    rw [hh,pow_add,mul_assoc] at hu
    exact ((mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^(q*d))).mp (hu.trans_eq (mul_one _).symm)).trans
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
  have he : η ≤ 3*q := by omega
  rw [Nat.add_mul,pow_add,mul_right_comm]
  exact (pow_le_pow_right₀ (by norm_num) he).trans (le_mul_of_one_le_left (by positivity) hd)

theorem shift_coordinate (hk : k ∈ Icc (p-(d+3)) (p+A)) :
    ∃ w : ℂ, ‖w‖ ≤ ‖z‖+((d+3+A:ℕ):ℝ) ∧ point q p e z = point q k e w := by
  obtain ⟨hk₁,hk₂⟩ := hk
  refine ⟨z+((k:ℂ)-p),?_,?_⟩
  · have hh : ‖(k:ℂ)-p‖ ≤ ((d+3+A:ℕ):ℝ) := by
      rw [← ofReal_natCast,← ofReal_natCast p,← ofReal_sub,norm_real,Real.norm_eq_abs]
      have h₁ : p ≤ k+(d+3+A) := by omega
      have h₂ : k ≤ p+(d+3+A) := by omega
      have ha : (p:ℝ) ≤ k+((d+3+A:ℕ):ℝ) := by exact_mod_cast h₁
      have hb : (k:ℝ) ≤ p+((d+3+A:ℕ):ℝ) := by exact_mod_cast h₂
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    exact (norm_add_le _ _).trans (by gcongr)
  unfold point
  rw [show (k:ℂ)-(z+(k-p)) = p-z by ring]

end LeanLibrary.TunedHeightExclusion
