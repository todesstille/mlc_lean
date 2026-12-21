module

public import LeanLibrary.ComplexDynamics.MovingFlightMarks.Result

/-! Physical normalization of the two endpoints of a second turn. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ScaledHornProjection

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

open LeanLibrary.ParabolicReturn

def phaseOf (a : ℂ) := -1+a

def base (G : ℂ → ℂ → ℂ) (a : ℂ) := restriction (G (phaseOf a))

def scaled (X : ℂ → ℂ) (a : ℂ) := criticalValue * X (phaseOf a)

def scaledEnd (H : ℂ → ℝ → ℂ) (a : ℂ) (t : ℝ) := criticalValue * H (phaseOf a) t

def readout (G : ℂ → ℂ → ℂ) (u z : ℂ) := transit (restriction (G u)) (criticalValue*z)

theorem centered : phaseOf a₁ ∈ ball (-1:ℂ) ρ ↔ a₁ ∈ ball (0:ℂ) ρ := by
  simp [phaseOf,mem_ball,dist_eq_norm]

theorem rotate (a : ℂ) : turn (phaseOf a) = turn a := by
  have hh := turn_shift (phaseOf a) 1
  rw [show phaseOf a + ((1:ℕ):ℂ) = a by unfold phaseOf;push_cast;ring] at hh
  exact hh.symm

theorem regular_phase (a : ℂ) : AnalyticAt ℂ phaseOf a := analyticAt_const.add analyticAt_id

theorem transition (G : ℂ → ℂ → ℂ) (a z : ℂ) :
    twist (base G a) (turn a) (criticalValue*z) = criticalValue * horn G (phaseOf a) z := by
  rw [horn,project,rotate,mul_div_cancel₀ _ cv_ne]
  rfl

theorem physical_time (G : ℂ → ℂ → ℂ) (X : ℂ → ℂ) (a : ℂ) (i : ℕ) :
    atTime (base G) (scaled X) i a =
      criticalValue * (horn G (phaseOf a))^[i] (X (phaseOf a)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [atTime,iterate_succ_apply',← atTime,ih,transition,iterate_succ_apply']

end LeanLibrary.ScaledHornProjection
