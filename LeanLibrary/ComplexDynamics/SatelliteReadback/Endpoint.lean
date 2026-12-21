module

public import LeanLibrary.ComplexDynamics.SatelliteReadback.Single

/-! SatelliteReadback — Endpoint. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteReadback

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

open LeanLibrary.ReciprocalFlight LeanLibrary.QuantitativeInverse LeanLibrary.ParabolicInfinity
open LeanLibrary.InfinityJet LeanLibrary.NearParabolicFamily

/-- Admissibility of one specified dynamic endpoint on the parameter
neighbourhood. Only its reading and reciprocal coordinate are needed. -/
def Allowed (n l m : ℕ) (C δ : ℝ) (Y G : ℂ → ℂ → ℂ) (ρ K D : ℝ) (v : ℂ) (t : ℝ) :=
  ∀ u ∈ ball (-1:ℂ) ρ, RootPetal.ready n l m C δ Y u (goal n v u t) ∧
    4*K * ‖readout G u (output n m C δ Y v u t) + D‖ ≤ D

theorem estimate (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hw : ‖w‖ = 1) (ht : h ≤ t) (ha : Allowed n l m C δ Y G ρ K D w t) :
    Estimate D {t} (fun _ => problem n m M C δ Y G w e k t) := by
  let H := scaledEnd (output n m C δ Y w)
  refine one_mark (H := fun a => H a t) (g.ports.markings g.data g.fits) b he hk
    ?_ (fun _ hu => (ha _ (centered.mpr hu)).2)
  intro a hu
  have hh := centered.mpr hu
  have hf := (g.free _ hh).trans_le ht
  have hy := (LeanLibrary.RightAccess.analytic_ray hw hf).comp
    (g.data.parameter (ball_subset_ball g.fits hh))
  have hz := (g.data.mark_analytic (ha _ hh).1).comp
    (f := fun z => (z,goal n w z t)) (analyticAt_id.prod hy)
  exact analyticAt_const.mul (hz.comp (f := phaseOf) (regular_phase a))

def alignedAt (n m M : ℕ) (C δ : ℝ) (Y G : ℂ → ℂ → ℂ) (e : ℂ) (k j : ℕ)
    (w : ℂ) (t : ℝ) (s : ℂ) :=
  let u := phase e k s
  (quadraticMap (plane n u))^[j] (finalPoint n m M C δ Y G e k s) =
    (quadraticMap (plane n u))^[m] (goal n w u t)

theorem zero (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hs : s ∈ disc D) (hj : (j:ℝ) < R+m)
    (hx : alignedAt n m M C δ Y G e k j w t s) :
    problem n m M C δ Y G w e k t s = 0 := by
  unfold problem equation mismatch
  rw [hit ((g.ports.markings g.data g.fits).base _ (b.offset he hk hs))]
  change atTime _ _ _ _ = _
  rw [physical_time]
  exact congrArg (LeanLibrary.InouShishikuraDomain.criticalValue * ·) (recover g b he hk hs hj hx)

end LeanLibrary.SatelliteReadback
