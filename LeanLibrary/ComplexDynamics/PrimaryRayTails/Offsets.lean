module

public import LeanLibrary.ComplexDynamics.PrimaryRayTails.Primary

/-! PrimaryRayTails — Offsets. -/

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

/-- For every small fixed offset radius choose a single finite depth
that works simultaneously at all sufficiently large primary periods. -/
theorem offsets (hε : 0 < ε) :
    ∃ d : ℕ, 4 ≤ d ∧ ∀ᶠ q : ℕ in atTop,
      ∀ b ∈ ({firstAngle q,2*firstAngle q} : Set ℝ),
      ∀ t ∈ Ioc 0 ((2:ℝ)^(q*d))⁻¹,
        parameterRay (direction b) t ∈ plane q '' ball (0:ℂ) ε := by
  obtain ⟨B,K,h⟩ := ReciprocalFlight.bounds
  have hh := frames (zero_lt_one.trans_le h.unit)
  obtain ⟨j,hj,hj',hl⟩ := (hh.and ((tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (8:ℝ))).and (tendsto_natCast_atTop_atTop.eventually h.levels))).exists
  obtain ⟨l,m,C,δ,ρ,R,hρ,hρ',h₀⟩ := hj
  obtain ⟨N,hN,hN'⟩ := ((starts hl hj' hρ).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.eventually (gt_mem_nhds hε))).exists
  refine ⟨2*j+2*N+4,by omega,?_⟩
  suffices hh : ∀ᶠ n : ℕ in atTop, ∀ b ∈ ({firstAngle (n+1),2*firstAngle (n+1)} : Set ℝ),
      ∀ t ∈ Ioc 0 ((2:ℝ)^((n+1)*(2*j+2*N+4)))⁻¹,
        parameterRay (direction b) t ∈ plane (n+1) '' ball (0:ℂ) ε from
    by
      obtain ⟨N,hN⟩ := eventually_atTop.mp hh
      refine eventually_atTop.mpr ⟨N+1,?_⟩
      rintro (_|n) hn
      · omega
      exact hN _ (by omega)
  filter_upwards [h₀,OuterBridge.physical 2,eventually_gt_atTop 0] with n hn hi hn' b hb t ht
  obtain ⟨Y,G,hg⟩ := hn
  have hs : ball (-1:ℂ) ρ ⊆ closedBall (0:ℂ) 2 := by
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    have ha := dist_triangle z (-1) 0
    rw [dist_zero_right,dist_zero_right,norm_neg,norm_one] at ha
    linarith [mem_ball.mp hz]
  rw [← height_eq] at ht
  obtain ⟨u,hu,he⟩ := hg.tails hN hn' (formal hn') (hi.1.mono hs)
    _ (belongs hn' hb) t ht
  refine ⟨u+1,?_,(translate n u).symm.trans he⟩
  rw [mem_ball_zero_iff]
  rw [mem_ball,dist_eq_norm,sub_neg_eq_add] at hu
  exact hu.trans hN'

end LeanLibrary.PrimaryRayTails
