module

public import LeanLibrary.ComplexDynamics.SecondPhysicalWindow.Result

/-! Recover a projected marked point from the exact physical iterate. -/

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

/-- Reading back through a bounded forward delay needs no inverse
branch on the physical orbit. -/
theorem recover (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hs : s ∈ disc D) (hj : (j:ℝ) < R+m)
    (hx : (quadraticMap (plane n (phase e k s)))^[j]
      (finalPoint n m M C δ Y G e k s) =
      (quadraticMap (plane n (phase e k s)))^[m] x) :
    let a := phase e k s
    (horn G a)^[k] (input n m M C δ Y a) = printMark n m C δ Y a x := by
  intro a
  let w := mark n m M C δ Y G e k s
  obtain ⟨hl,hr,hc⟩ := (sheet_on_disc (g.ports.markings g.data g.fits) b he hk).2 s hs
  change 1 < w.re at hl
  change w.re < 2 at hr
  have ha : a ∈ ball (-1:ℂ) ρ := centered.mpr (b.offset he hk hs)
  have hu := ball_subset_ball g.fits ha
  have hw := (g.data.width_bound hu).1
  have h₀ : w.re+j < n-C := by linarith [g.positive,g.room,g.norm,Nat.cast_nonneg (α := ℝ) l]
  have hz : w+j ∈ gate n C δ a := by
    refine ⟨hu,?_,?_⟩ <;> rw [add_re,natCast_re] <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  have hb : w ∈ LeanLibrary.OrbitComparison.band (width n C a+1) :=
    ⟨hl.le,by linarith [Nat.cast_nonneg (α := ℝ) j]⟩
  have hi : row n Y a (w+j) = advance n m a x := by
    change (quadraticMap (plane n a))^[j] (row n Y a w) = _ at hx
    rw [plane,row,walk (g.data.panel hu) hb (by linarith)] at hx
    exact hx
  rw [printed g.data hz hi,turn_shift]
  exact hc.2

end LeanLibrary.SatelliteReadback
