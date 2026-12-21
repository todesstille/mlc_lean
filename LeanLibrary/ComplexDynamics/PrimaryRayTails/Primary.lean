module

public import LeanLibrary.ComplexDynamics.PrimaryFlightWindow.Result

/-! Arbitrarily close terminal tails at both primary parameter angles. -/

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

theorem translate (n : ℕ) (u : ℂ) : plane n u = plane (n+1) (u+1) := by
  simp [plane,CriticalShot.angle]

theorem root_eq (n : ℕ) : plane n (-1) = plane (n+1) 0 := by
  simpa using translate n (-1)

theorem belongs (hn : 0 < n)
    (hb : b ∈ ({firstAngle (n+1),2*firstAngle (n+1)} : Set ℝ)) :
    direction b ∈ parameterAccess (plane n (-1)) := by
  have hh := TruncatedWake.primary (show 1 < n+1 by omega)
  rw [root_eq]
  refine ⟨?_,n+1,Nat.succ_pos _,RayDescent.side_period (by omega) hb⟩
  simp only [mem_insert_iff,mem_singleton_iff] at hb
  rcases hb with rfl|rfl
  · exact hh.left
  exact hh.right

theorem formal (hn : 0 < n) : Parabolic (n+1) (plane n (-1)) :=
  parameter_ray_formal (Nat.succ_pos _) (RayClock.exact_sides (by omega) (mem_insert _ _))
    (belongs hn (mem_insert _ _)).1

theorem height_eq (n j N : ℕ) :
    startHeight n j / 2^((2*N+1+j)*(n+1)) =
      ((2:ℝ)^((n+1)*(2*j+2*N+4)))⁻¹ := by
  rw [startHeight,TransitWindow.factor,div_eq_mul_inv,← mul_inv,← pow_add]
  congr 2;ring

end LeanLibrary.PrimaryRayTails
