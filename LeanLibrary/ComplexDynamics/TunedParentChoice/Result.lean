module

public import LeanLibrary.ComplexDynamics.TunedParentChoice.Matched

/-! TunedParentChoice — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TunedParentChoice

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

open LeanLibrary.TunedHeightExclusion

open LeanLibrary.SecondPhaseCut LeanLibrary.SecondAccessCap
variable {x : ℂ} {X : ℝ} {A L : ℕ}

/-- A top-height bound in the exit chart suffices to select the
correct parent branch. All later denominators use the same sign. -/
theorem low_from_top (B : ℝ) (A : ℕ) :
    ∃ L N : ℕ, ∀ q ≥ N, ∀ m ≥ N, ∀ X ∈ ({firstAngle q,2*firstAngle q} : Set ℝ),
    ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ r ∈ ({1,(2:ℝ)^q} : Set ℝ),
    ∀ e : ℂ, (e = 1 ∨ e = -1) →
    let v := direction (X+σ*r*firstAngle (q*m))
    SecondPhaseCut.scaled q m e (parameterRay v (top q m)) ≤ m →
    ∀ p ≥ m+L, p+A+5 ≤ 2*m →
    ∀ z : ℂ, ‖z‖ ≤ B → ∀ t > (0:ℝ), parameterRay v t = point q p e z →
      2^((p+A)*q)*t < 1 := by
  obtain ⟨L,N,hN⟩ := matched B A
  obtain ⟨K,hK⟩ := near
  obtain ⟨H,hH⟩ := eventually_atTop.mp (LeanLibrary.MeridianArc.scale 1)
  refine ⟨L,N+K+H+4,?_⟩
  intro q hq m hm X hX σ hσ r hr e he v hv p hp hp' z hz t ht hx
  obtain ⟨η,_,hη,hg⟩ := hN q (by omega) m (by omega) X hX
  obtain ⟨f,hf,hh⟩ := hK q (by omega) m (by omega) X hX
  obtain ⟨_,h₁,h₂,_⟩ := SharpSecondCap.shift (m := m) (by omega) (by omega) hX hσ hr
  have ha : 1/(2:ℝ)^(q*m) ≤ top q m :=
    (div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)).trans
      (top_bound (by omega) (by omega))
  have ht₀ : 0 < top q m := by unfold top;positivity
  have hb : SecondPhaseCut.scaled q m f (parameterRay v (top q m)) ≤ m :=
    hh _ (right_mem_Icc.mpr ha) _ (by linarith)
  have hc : f = e := separate (hH q (by omega))
    (by exact_mod_cast (show 1 ≤ m by omega)) he hf hv hb
  subst f
  apply hg e he hh m (by omega) p hp hp' σ hσ r hr z hz t ht
  change parameterRay (direction (X+σ*r*firstAngle (q*m))) t = _ at hx
  rwa [← hη]

end LeanLibrary.TunedParentChoice
