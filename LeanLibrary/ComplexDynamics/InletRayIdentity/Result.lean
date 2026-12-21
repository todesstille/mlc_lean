module

public import LeanLibrary.ComplexDynamics.InletRayIdentity.Anchor

/-! InletRayIdentity — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletRayIdentity

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.CommonPetal LeanLibrary.LiftedHorn LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.CriticalInverse LeanLibrary.AnalyticMotion LeanLibrary.HyperbolicComponents
open LeanLibrary.MovingFlight LeanLibrary.HolomorphicCollar
variable {f Z : ℂ → ℂ} {z w x u : ℂ} {r C δ : ℝ} {n l : ℕ} {Y G : ℂ → ℂ → ℂ}

open LeanLibrary.RootPetal

open LeanLibrary.RegularOrbit LeanLibrary.OrbitComparison LeanLibrary.PetalLimit
open LeanLibrary.QuadraticClock LeanLibrary.JointTransit LeanLibrary.IncomingBasin
variable {d : ℕ → ℕ} {p : ℕ → ℂ} {P Q : ℕ → ℂ → ℂ → ℂ} {U V : ℕ → ℂ → ℂ} {m : ℕ}

open LeanLibrary.PetalReading

open LeanLibrary.TransitGreen LeanLibrary.HornContinuation
open LeanLibrary.MarkedProjection
variable {M : ℕ} {a : ℕ → ℂ} {B R h : ℝ} {e s : ℂ} {j i k N η : ℕ}

open LeanLibrary.MovingFlightMarks LeanLibrary.TurnQuotient
open LeanLibrary.ParabolicInfinity
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ} {J : Set ℝ}

open LeanLibrary.ScaledHornProjection LeanLibrary.ParabolicReturn

open LeanLibrary.HornReciprocal LeanLibrary.SecondTransitChart LeanLibrary.ReturningHalfPlane
open LeanLibrary.FlightSelection LeanLibrary.OrbitClockIdentity LeanLibrary.PhysicalFlightMarks
variable {c W : ℂ} {v₁ v₂ : ℕ → ℂ}

open LeanLibrary.TerminalTimeLimit

open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights
open LeanLibrary.SuccessiveCharts LeanLibrary.ParameterHeight LeanLibrary.SatelliteReadback
open LeanLibrary.SecondPhysicalWindow LeanLibrary.SatelliteResidue LeanLibrary.TransitWindow

open LeanLibrary.TerminalHeightTransfer

open LeanLibrary.ForwardSatelliteTime LeanLibrary.FullTurnLift
open LeanLibrary.RepellingFatou LeanLibrary.ReciprocalFlight LeanLibrary.InfinityJet
variable {y : ℂ} {S T : Set ℂ}

open LeanLibrary.LavaursFibers

open LeanLibrary.InletOrbitClock

open LeanLibrary.InletCalibration

variable {L : ℝ} {u₀ : ℂ → ℂ} {r' : ℕ}

open LeanLibrary.InletHeightGap

open LeanLibrary.DoublePassageDelay

open LeanLibrary.SymmetricDrift LeanLibrary.RotatedPolygon LeanLibrary.FullTurnShadow
variable {v : ℂ}

open LeanLibrary.InletReversal

open LeanLibrary.InletRayBranch

open LeanLibrary.DynamicalRays LeanLibrary.HighRayLevels LeanLibrary.UpperRayContinuity
open LeanLibrary.ExternalEscape LeanLibrary.ParameterRays LeanLibrary.RayExceptions
open LeanLibrary.PeriodicDirections LeanLibrary.RayDescent LeanLibrary.FlightClock
variable {c₀ x₀ y₀ : ℂ → ℂ} {b₁ : ℂ} {q : ℕ}

/-- The extra lifting time may initially depend on the phase. The
identity theorem fixes one such time. The anchored periodic angle
then holds throughout the connected family. -/
theorem locate {d b J R₀ : ℕ} (ht : 0 < t) (hv : periodicDirection q v)
    (hi : i+η = J*q) (hj : j*q ≤ i)
    (hs : IsPreconnected S) (ho : (interior S).Nonempty)
    (hc : AnalyticOnNhd ℂ c₀ S) (hx : AnalyticOnNhd ℂ x₀ S)
    (hH : ∀ s ∈ S, potential (c₀ s) 0 < t / 2^(j*q))
    (hb : b₁ ∈ S) (ha : parameterRay (squareIter η v) (t / 2^i) = c₀ b₁)
    (hf : (quadraticMap (c₀ b₁))^[d] (x₀ b₁) = (quadraticMap (c₀ b₁))^[b] (c₀ b₁))
    (hd : m+j*q+d ≤ R₀)
    (he : ∀ s ∈ S, ∃ l : ℕ,
      (quadraticMap (c₀ s))^[l+R₀] (x₀ s) =
        (quadraticMap (c₀ s))^[m] (upperRay (c₀ s) v t)) :
    ∃ H ≥ d, ∀ s ∈ S, (quadraticMap (c₀ s))^[H] (x₀ s) = upperRay (c₀ s) v (t / 2^(j*q)) := by
  have hg : AnalyticOnNhd ℂ (fun s => upperRay (c₀ s) v t) S := by
    intro s h
    exact (RightAccess.analytic_ray hv.1 ((hH s h).trans_le (div_le_self ht.le
      (one_le_pow₀ (by norm_num))))).comp (hc s h)
  obtain ⟨l,_,hl⟩ := rigidity hs ho (fun l => orbit_analytic hc hx (l+R₀))
    (fun _ => orbit_analytic hc hg m) (fun s h => by
      obtain ⟨l,h⟩ := he s h
      exact ⟨l,0,h⟩)
  let H := l+R₀-(m+j*q)
  have hh : l+R₀ = m+j*q+H := by unfold H;omega
  have h₀ : d ≤ H := by unfold H;omega
  have h₁ := anchored ht hv hi hj ha hh h₀ hf (hl hb)
  exact ⟨H,h₀,periodic hs hc hx hb hv hh hH h₁ (fun _ hz => hl hz)⟩

end LeanLibrary.InletRayIdentity
