module

public import LeanLibrary.ComplexDynamics.PrimaryRayTails.Offsets

/-! PrimaryRayTails — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrimaryRayTails

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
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
variable {M : ℝ} {a : ℕ → ℂ}

open LeanLibrary.MovingFlightMarks LeanLibrary.TurnQuotient
open LeanLibrary.ParabolicInfinity
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ}

open LeanLibrary.HornAttraction LeanLibrary.ScaledHornProjection LeanLibrary.ParabolicReturn

open LeanLibrary.HornReciprocal

open LeanLibrary.PathLimits LeanLibrary.PeriodicAnchor LeanLibrary.RepellingAccess
open LeanLibrary.FirstAccess

open LeanLibrary.PhysicalFlightMarks LeanLibrary.OppositeDepths LeanLibrary.TransitWindow
open LeanLibrary.RayExceptions LeanLibrary.UnitFractionOrbit LeanLibrary.SuccessiveCharts
open LeanLibrary.ParameterRays
variable {S T : Set ℂ} {i j : ℕ} {R : ℝ}

open LeanLibrary.PrimaryFlightWindow

open LeanLibrary.DynamicalRays LeanLibrary.PeriodicParameterPair
open LeanLibrary.ParabolicAccessPeriod LeanLibrary.ParabolicRoots
open LeanLibrary.ReciprocalFlight LeanLibrary.MovingFlightMarks
variable {q N : ℕ} {b : ℝ}

/-- The terminal regime of Kapiamba (v1), Proposition B. The scaled
radius may be prescribed before the depth threshold is chosen. -/
theorem tails (hε : 0 < ε) :
    ∃ d : ℕ, 4 ≤ d ∧ ∀ᶠ q : ℕ in atTop,
      ∀ b ∈ ({firstAngle q,2*firstAngle q} : Set ℝ),
      ∀ t ∈ Ioc 0 ((2:ℝ)^(q*d))⁻¹,
        (q:ℝ)^3 * dist (parameterRay (direction b) t) (plane q 0) < ε := by
  obtain ⟨d,hd,hh⟩ := offsets (show 0 < ε/42 by positivity)
  refine ⟨d,hd,?_⟩
  filter_upwards [hh,MeridianArc.scale (ε/42)] with q h ht b hb t hs
  obtain ⟨u,hu,he⟩ := h _ hb _ hs
  rw [← he]
  have hg := mem_ball_zero_iff.mp hu
  refine (ht u 0 hg.le (by rw [norm_zero];positivity)).2.trans_lt ?_
  rw [dist_zero_right];linarith

end LeanLibrary.PrimaryRayTails
