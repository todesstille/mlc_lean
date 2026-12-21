module

public import LeanLibrary.ComplexDynamics.TunedHeightExclusion.Hole

/-! TunedHeightExclusion — Upper. -/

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

theorem tuned {c : ℂ} (hb : Branch q η i τ t c) (hd : d ≤ i)
    {a : ℤ} (ha : 0 < |(a:ℝ)|) (hl : |(a:ℝ)| < 2^d)
    (hx : parameterRay (direction (2^η*firstAngle q + (a:ℝ)*firstAngle d)) t = c) :
    τ*t*2^d < |(a:ℝ)*firstAngle d| := by
  have hh := hole hb hd ha hl hx
  have ht : 1 < (2:ℝ)^d := by
    have hu : (1:ℝ) ≤ |(a:ℝ)| := by
      have ha' : 0 < |a| := by exact_mod_cast ha
      exact_mod_cast (show 1 ≤ |a| by omega)
    exact hu.trans_lt hl
  have he : (a:ℝ)*firstAngle d - (a:ℝ)/2^d = ((a:ℝ)*firstAngle d)/2^d := by
    unfold firstAngle
    have h₀ : (2:ℝ)^d-1 ≠ 0 := by linarith
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^d)] at hh
  exact (lt_div_iff₀ (by positivity)).mp hh

theorem integer_offset (hσ : σ = 1 ∨ σ = -1) (hr : b' ∈ ({1,(2:ℝ)^q} : Set ℝ)) :
    ∃ a : ℤ, (a:ℝ) = σ*b' := by
  simp only [mem_insert_iff,mem_singleton_iff] at hr
  rcases hσ with rfl|rfl <;> rcases hr with rfl|rfl
  · exact ⟨1,by simp⟩
  · exact ⟨2^q,by simp⟩
  · exact ⟨-1,by simp⟩
  exact ⟨-(2^q),by simp⟩

theorem upper {c : ℂ} (hb : Branch q η i τ t c) (hd : q*m ≤ i)
    (hη : η ≤ 1) (hq : 3 ≤ q) (hm : 4 ≤ m) (hσ : σ = 1 ∨ σ = -1)
    (hr : b' ∈ ({1,(2:ℝ)^q} : Set ℝ))
    (hx : parameterRay (direction (2^η*firstAngle q + σ*b'*firstAngle (q*m))) t = c) :
    τ*t*2^(2*(q*m)) < 2*b' := by
  have hu : (2:ℝ)^η*firstAngle q ∈ ({firstAngle q,2*firstAngle q} : Set ℝ) := by
    interval_cases η <;> simp
  obtain ⟨hr',hh,_,_⟩ := SharpSecondCap.shift (m := m) hq hm hu hσ hr
  rw [add_sub_cancel_left] at hh
  obtain ⟨a,ha⟩ := integer_offset hσ hr
  have hl : b' ≤ (2:ℝ)^q := by
    rcases (show b' = 1 ∨ b' = 2^q by simpa using hr) with rfl|rfl
    · exact one_le_pow₀ (by norm_num)
    exact le_rfl
  have he : |(a:ℝ)| = b' := by
    rw [ha,abs_mul,abs_of_pos (zero_lt_one.trans_le hr')]
    rcases hσ with rfl|rfl <;> simp
  have hp : q < q*m := by nlinarith
  have hz := tuned hb hd (he.trans_gt (zero_lt_one.trans_le hr'))
    (he.trans_lt (hl.trans_lt (pow_lt_pow_right₀ (by norm_num) hp))) (by rw [ha];exact hx)
  rw [ha] at hz
  have ht := hz.trans hh
  rw [← mul_div_assoc] at ht
  rw [two_mul,pow_add,← mul_assoc]
  exact (lt_div_iff₀ (by positivity)).mp ht

end LeanLibrary.TunedHeightExclusion
