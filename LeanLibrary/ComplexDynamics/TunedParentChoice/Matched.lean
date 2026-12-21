module

public import LeanLibrary.ComplexDynamics.TunedParentChoice.Cone

/-! TunedParentChoice — Matched. -/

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

theorem matched (B : ℝ) (A : ℕ) :
    ∃ L N : ℕ, ∀ q ≥ N, ∀ m ≥ N, ∀ X ∈ ({firstAngle q,2*firstAngle q} : Set ℝ),
      ∃ η : ℕ, η ≤ 1 ∧ X = 2^η*firstAngle q ∧
        ∀ e : ℂ, (e = 1 ∨ e = -1) → Near q m X e → Low q η L A B e := by
  obtain ⟨L,N,M,h⟩ := later B A
  obtain ⟨K,hK⟩ := near
  obtain ⟨D,hD⟩ := eventually_atTop.mp (h.and (LeanLibrary.MeridianArc.scale 1))
  refine ⟨L,N+M+K+D+12,?_⟩
  intro q hq m hm X hX
  obtain ⟨hh,hs⟩ := hD q (by omega)
  have he {f : ℂ} (hf : f = 1 ∨ f = -1) :
      ∃ η : ℕ, η ≤ 1 ∧ Low q η L A B f ∧
        ∀ e : ℂ, (e = 1 ∨ e = -1) → Near q m (2^η*firstAngle q) e → f = e := by
    obtain ⟨η,hη,hl,hp⟩ := hh f hf
    obtain ⟨z,hz,hz'⟩ := hp (m-3) (by omega)
    exact ⟨η,hη,hl,fun _ ha hb => identify (by omega) (by omega) hs ha hf hη hb hz
      (by omega) hz'⟩
  obtain ⟨i,hi,hl,hi'⟩ := he (f := 1) (Or.inl rfl)
  obtain ⟨j,hj,hg,hj'⟩ := he (f := -1) (Or.inr rfl)
  have hn : i ≠ j := by
    rintro rfl
    obtain ⟨e,he',hh⟩ := hK q (by omega) m (by omega) _ (edge hi)
    have hne := (hi' e he' hh).trans (hj' e he' hh).symm
    norm_num at hne
  have hx : X = 2^i*firstAngle q ∨ X = 2^j*firstAngle q := by
    simp only [mem_insert_iff,mem_singleton_iff] at hX
    interval_cases i <;> interval_cases j <;> simp only [pow_zero,pow_one,one_mul] <;> tauto
  rcases hx with rfl|rfl
  · exact ⟨i,hi,rfl,fun _ he' ht => hi' _ he' ht ▸ hl⟩
  exact ⟨j,hj,rfl,fun _ he' ht => hj' _ he' ht ▸ hg⟩

end LeanLibrary.TunedParentChoice
