module

public import LeanLibrary.ComplexDynamics.FullTurnLift.Bounds

/-! FullTurnLift — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FullTurnLift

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
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ} {J : Set ℝ}

open LeanLibrary.ScaledHornProjection

open LeanLibrary.RayClock LeanLibrary.TerminalParameters
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
variable {i j k : ℕ} {y v : ℂ}

open LeanLibrary.ReturnHeights

theorem critical_link {c : ℂ} (h : related c ((quadraticMap c)^[j] 0) y) : related c c y := by
  obtain ⟨p,q,hg⟩ := h
  refine ⟨p+j,1+q,?_⟩
  rw [iterate_add_apply _ 1,← hg,← iterate_add_apply _ p j,← iterate_add_apply,
    Nat.add_comm 1,iterate_add_apply]
  simp [quadraticMap,iterate_add_apply]

theorem critical_budget {c : ℂ}
    (h : potential c y ≤ 2^((2*k+1)*(n+1)) * potential c
      ((quadraticMap c)^[m*(n+1)] 0)) :
    potential c y ≤ 2^((2*k+1+m)*(n+1)) * parameterHeight c := by
  rw [quadratic_height,← mul_assoc,← pow_add,← Nat.add_mul] at h
  have hh : potential c 0 ≤ parameterHeight c := by
    have hg := quadratic_height c 0 1
    simp [quadraticMap] at hg
    unfold parameterHeight
    linarith [show 0 ≤ potential c 0 from Polynomial.dynamicalGreen_nonneg (by simp) _]
  exact h.trans (mul_le_mul_of_nonneg_left hh (by positivity))

theorem capture {c : ℂ} (h : RayDescent.marked c v y)
    (ht : related c ((quadraticMap c)^[j] 0) y) : captured v c :=
  ⟨y,h,critical_link ht⟩

end LeanLibrary.FullTurnLift
