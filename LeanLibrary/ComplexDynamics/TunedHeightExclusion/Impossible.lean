module

public import LeanLibrary.ComplexDynamics.TunedHeightExclusion.Upper

/-! TunedHeightExclusion — Impossible. -/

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

theorem impossible (hb : Sector q p M η τ e) (hη : η ≤ 1) (hq : 3 ≤ q) (hm : 4 ≤ m)
    (hd : m+M+1 ≤ p) (hu : p+5 ≤ 2*m) (hτ : 2 ≤ τ*2^q)
    (hσ : σ = 1 ∨ σ = -1) (hr : b' ∈ ({1,(2:ℝ)^q} : Set ℝ))
    (ht : bandHeight q p η t) (hz : ‖z‖ ≤ (M:ℝ)/4)
    (hx : parameterRay (direction (2^η*firstAngle q + σ*b'*firstAngle (q*m))) t =
      point q p e z) : False := by
  obtain ⟨i,hi,hb'⟩ := hb
  have hd' : q*m ≤ i := by
    have hh := Nat.mul_le_mul_right q (show m+1 ≤ p-M by omega)
    rw [Nat.add_mul,one_mul,mul_comm m,← hi] at hh
    omega
  have hp := upper ((hb' t ht).2 z hz) hd' hη hq hm hσ hr hx
  have hl := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans ht.1
  have ht' := pos_of_mul_pos_right (zero_lt_one.trans_le hl) (by positivity)
  have he : 2^q * 2^q ≤ t*(2:ℝ)^(2*(q*m)) := by
    have hh := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (2:ℝ)^q*2^q)
    rw [mul_one,← mul_assoc,← pow_add,← pow_add,mul_comm _ t] at hh
    have hg := Nat.mul_le_mul_right q hu
    rw [show (p+5)*q = q+q+(p+3)*q by ring,show 2*m*q = 2*(q*m) by ring] at hg
    rw [← pow_add]
    exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hg) ht'.le)
  have ha : b' ≤ (2:ℝ)^q := by
    rcases (show b' = 1 ∨ b' = 2^q by simpa using hr) with rfl|rfl
    · exact one_le_pow₀ (by norm_num)
    exact le_rfl
  have hτ' := (pos_of_mul_pos_left (zero_lt_two.trans_le hτ) (by positivity)).le
  have hh := (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)).trans
    (mul_le_mul_of_nonneg_right hτ (by positivity))
  rw [mul_assoc] at hh
  rw [mul_assoc] at hp
  exact hp.not_ge (hh.trans (mul_le_mul_of_nonneg_left he hτ'))

end LeanLibrary.TunedHeightExclusion
