module

public import LeanLibrary.ComplexDynamics.AngularReadback.Continue

/-! AngularReadback — Pin. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AngularReadback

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

/-- Once a forward direction belongs to the narrow dynamic sector,
the parameter angle is uniquely determined, with no ambiguity from
the exponentially many inverse branches. -/
theorem pin (g : Frame n l m M C δ Y G (label id 1 n) h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hi : InjOn (plane n) (ball (-1:ℂ) ρ))
    (hc : Clocked n m M C δ Y G D R e k i) (hw : Wide n l m C δ Y G h ρ K D τ)
    (hu : ‖u‖ = 1) (hp : squareIter i u = label id 1 n) (ht : 0 < t)
    (hf : 2^i*t ∈ interval n h)
    (ha : ∃ s ∈ disc D, parameterRay u t = plane n (phase e k s))
    (hα : |α| ≤ τ*t)
    (hs : s ∈ disc D) (hv : ‖w‖ = 1) (hx : parameterRay w t = plane n (phase e k s)) :
    squareIter i w = squareIter i (u * direction α) → w = u * direction α := by
  obtain ⟨z,hz,hz'⟩ := follow g b he hk hi hc hw hu hp ht hf ha hα
  have hn : ‖u * direction α‖ = 1 := by rw [norm_mul,hu,direction_norm,one_mul]
  intro hh
  have hy : Allowed n l m C δ Y G ρ K D (squareIter i (u * direction α)) (2^i*t) := by
    rw [iterate_rotation,hp]
    apply hw _ hf
    rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^i),mul_left_comm τ]
    exact mul_le_mul_of_nonneg_left hα (by positivity)
  exact (hc.injective g b he hk hz hn ht hz' hf.1 hy hs hv hx hh.symm).2.symm

def Branch (q η i : ℕ) (τ t : ℝ) (c : ℂ) :=
  ∀ w : ℂ, ‖w‖ = 1 → parameterRay w t = c →
    ∀ α : ℝ, |α| ≤ τ*t →
      let u := direction (2^η*firstAngle q)
      squareIter i w = squareIter i (u * direction α) → w = u * direction α

theorem read_branch (g : Frame n l m M C δ Y G (label id 1 n) h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hi : InjOn (plane n) (ball (-1:ℂ) ρ))
    (hc : Clocked n m M C δ Y G D R e k i) (hw : Wide n l m C δ Y G h ρ K D τ)
    (hd : i+η = (M+k)*(n+1)) (ht : 0 < t) (hf : 2^i*t ∈ interval n h)
    (ha : ∃ s ∈ disc D, parameterRay (squareIter η (label id 1 n)) t = plane n (phase e k s))
    (hs : s ∈ disc D) :
    Branch (n+1) η i τ t (plane n (phase e k s)) := by
  have hp (d : ℕ) : squareIter (d*(n+1)) (label id 1 n) = label id 1 n := by
    induction d with
    | zero => simp [squareIter]
    | succ d ih => rw [Nat.succ_mul,power_add,g.angle.2,ih]
  have heq : direction (2^η*firstAngle (n+1)) = squareIter η (label id 1 n) := by
    simp [label,← angle_power,angleAfter]
  intro w hv hx α hα
  dsimp only
  rw [heq]
  refine pin g b he hk hi hc hw (by simp [squareIter,norm_pow,g.angle.1]) ?_ ht hf ha hα hs hv hx
  rw [← power_add,hd,hp]

end LeanLibrary.AngularReadback
