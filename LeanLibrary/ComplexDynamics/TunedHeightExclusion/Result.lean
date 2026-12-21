module

public import LeanLibrary.ComplexDynamics.TunedHeightExclusion.Bands

/-! TunedHeightExclusion — Result. -/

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

variable {A L : ℕ}

def Low (q η L A : ℕ) (B : ℝ) (e : ℂ) :=
  ∀ m ≥ 4, ∀ p ≥ m+L, p+A+5 ≤ 2*m →
  ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ r ∈ ({1,(2:ℝ)^q} : Set ℝ),
  ∀ z : ℂ, ‖z‖ ≤ B → ∀ t > (0:ℝ),
    parameterRay (direction (2^η*firstAngle q+σ*r*firstAngle (q*m))) t = point q p e z →
    2^((p+A)*q)*t < 1

/-- At every sufficiently later second period (short of twice the
tuned period), the height of any hit is below the local Green scale
by *any prescribed fixed number* of additional parent periods. -/
theorem later (B : ℝ) (A : ℕ) :
    ∃ L N M : ℕ, ∀ᶠ q : ℕ in atTop, ∀ e : ℂ, (e = 1 ∨ e = -1) →
    ∃ η : ℕ, η ≤ 1 ∧ Low q η L A B e ∧
      ∀ p ≥ N, ∃ z : ℂ, ‖z‖ ≤ (M:ℝ)/4 ∧
        parameterRay (direction (2^η*firstAngle q)) (2^η/2^((p+3)*q)) = point q p e z := by
  obtain ⟨d,hd⟩ := SatelliteTimeBound.translated B
  obtain ⟨M,⟨τ,hτ,N,hN⟩,hM⟩ := (AngularReadback.uniform.and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*(B+((d+3+A:ℕ):ℝ)))))).exists
  refine ⟨d+M+N+5,N,M,?_⟩
  filter_upwards [hd,hN,eventually_ge_atTop 3,
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
      (eventually_ge_atTop (2/τ))] with q hd' hn hq htau
  intro e he
  obtain ⟨η,hη,hh⟩ := hn e he
  refine ⟨η,hη,?_,?_⟩
  · intro m hm p hp h₂ σ hσ r hr z hz t ht hx
    by_contra! h
    have hu := hd' p (by omega) e he z hz
    change 2^(q*p)*parameterHeight (point q p e z) ≤ _ at hu
    rw [← hx,parameter_ray_height (direction_norm _) ht] at hu
    obtain ⟨k,hk,hk'⟩ := locate hη hq (by omega) hu h
    obtain ⟨w,hw,hw'⟩ := shift_coordinate (q := q) (e := e) (z := z) hk
    obtain ⟨hl,hh'⟩ := hk
    have hτ' : 2 ≤ τ*2^q := (div_le_iff₀' hτ).mp htau
    exact impossible (hh k (by omega)) hη hq hm (by omega) (by omega)
      hτ' hσ hr hk' (show ‖w‖ ≤ (M:ℝ)/4 by linarith) (hx.trans hw')
  intro p hp
  obtain ⟨_,_,hi⟩ := hh _ hp
  apply (hi _ ?_).1
  unfold bandHeight
  rw [mul_div_cancel₀ _ (by positivity)]
  exact ⟨le_rfl,le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))⟩

end LeanLibrary.TunedHeightExclusion
