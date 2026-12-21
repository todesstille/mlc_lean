module

public import LeanLibrary.ComplexDynamics.AngularReadback.Result

/-! A height exclusion for tuned offsets at all later physical periods. -/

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

theorem addition (x y : ℝ) : direction (x+y) = direction x * direction y := by
  unfold direction
  rw [ofReal_add,neg_add,add_mul,Complex.exp_add]

theorem different (h : 0 < |α|) (h' : |α| < 1) : direction α ≠ 1 := by
  have hh : direction |α| ≠ 1 := by
    intro he
    have hg := unit_lift_unique ⟨h.le,h'⟩ (show (0:ℝ) ∈ Ico 0 1 from ⟨le_rfl,one_pos⟩)
      (by rw [he];simp [direction])
    exact h.ne hg.symm
  intro he
  apply hh
  rcases le_total 0 α with hl|hl
  · rwa [abs_of_nonneg hl]
  rw [abs_of_nonpos hl,← one_mul (direction (-α)),← he,← addition,add_neg_cancel,he]
  simp [direction]

/-- Every nontrivial dyadic lift, at any depth up to the synchronized
iterate, has a forbidden interval of radius τ times the height. -/
theorem hole {c : ℂ} (hb : Branch q η i τ t c) (hd : d ≤ i) {a : ℤ}
    (ha : 0 < |(a:ℝ)|) (hl : |(a:ℝ)| < 2^d)
    (hx : parameterRay (direction (2^η*firstAngle q + θ)) t = c) :
    τ*t < |θ-(a:ℝ)/2^d| := by
  by_contra! h
  let x := (2:ℝ)^η*firstAngle q
  let y := (a:ℝ)/2^d
  have hy : direction y ≠ 1 := by
    apply different <;> unfold y <;> rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^d)]
    · exact div_pos ha (by positivity)
    exact (div_lt_one (by positivity)).mpr hl
  have hz : squareIter d (direction (x+θ)) =
      squareIter d (direction x * direction (θ-y)) := by
    rw [addition,iterate_rotation,iterate_rotation, mul_sub,
      show (2:ℝ)^d*y = a from mul_div_cancel₀ _ (by positivity)]
    rw [sub_eq_add_neg,← Int.cast_neg,direction_periodic]
  have hi : squareIter i (direction (x+θ)) =
      squareIter i (direction x * direction (θ-y)) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [add_comm,power_add,power_add,hz]
  have he : direction (x+θ) = direction x * direction (θ-y) :=
    hb _ (direction_norm _) hx _ h hi
  rw [← addition] at he
  have hg := addition (x+(θ-y)) y
  rw [show x+(θ-y)+y = x+θ by ring,← he] at hg
  exact hy (mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [direction_norm];norm_num))
    (hg.symm.trans (mul_one _).symm))

end LeanLibrary.TunedHeightExclusion
