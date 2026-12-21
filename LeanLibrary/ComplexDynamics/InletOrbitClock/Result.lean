module

public import LeanLibrary.ComplexDynamics.InletOrbitClock.Pair

/-! InletOrbitClock — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletOrbitClock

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
variable {M : ℕ} {a : ℕ → ℂ} {B R h : ℝ} {e s : ℂ} {j i k N η : ℕ}

open LeanLibrary.MovingFlightMarks LeanLibrary.TurnQuotient
open LeanLibrary.ParabolicInfinity
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ} {J : Set ℝ}

open LeanLibrary.HornAttraction LeanLibrary.ScaledHornProjection LeanLibrary.ParabolicReturn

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

variable {v : ℂ}

/-- For each sign and length the same physical time works for every
point of the parameter disk and every point of the reciprocal inlet. -/
theorem simultaneous (g : Frame n l m M C δ Y G v h ρ K D R) (b : Start B K D ρ N)
    (he : e = 1 ∨ e = -1) (hk : N ≤ k) :
    ∃ i : ℕ, ∀ s ∈ disc D, ∀ w ∈ inlet K D,
      let a := detune e k s
      (quadraticMap (plane n (phaseOf a)))^[i] (inletPoint n Y G a w) =
        outletPoint n Y G k a w := by
  have hd : 0 < D := by linarith [b.large]
  have hp : 0 < K := by linarith [b.level.toBounds.large]
  have hm : (interior (disc D)).Nonempty := by
    rw [disc,interior_closedBall _ (by positivity)]
    exact ⟨_,mem_ball_self (by positivity)⟩
  have hn : (interior (inlet K D)).Nonempty := by
    rw [inlet,interior_closedBall _ (by positivity)]
    exact ⟨_,mem_ball_self (by positivity)⟩
  have hc := (aligned g b he hk).1
  have hf (w : ℂ) (hw : w ∈ inlet K D) (s : ℂ) (hs : s ∈ disc D) :=
    regular_pair g b he hk (FlightSelection.regular hd hs k e) rfl
      (b₀ := fun _ => w) analyticAt_const hs hw
  have hj (s : ℂ) (hs : s ∈ disc D) (w : ℂ) (hw : w ∈ inlet K D) :=
    regular_pair g b he hk (a₀ := fun _ => detune e k s) analyticAt_const rfl
      (b₀ := id) (p := w) analyticAt_id hs hw
  refine rectangles (S := disc D) (T := inlet K D) (convex_closedBall _ _).isPreconnected hm
    (convex_closedBall _ _).isPreconnected hn
    (F := fun i s w => (quadraticMap (plane n (phase e k s)))^[i]
      (inletPoint n Y G (detune e k s) w))
    (H := fun s w => outletPoint n Y G k (detune e k s) w)
    (fun i w hw => ?_) (fun w hw s hs => (hf w hw s hs).2) (fun i s hs => ?_)
    (fun s hs w hw => (hj s hs w hw).2) (fun s hs w hw => arrival g b he hk hs hw)
  · exact orbit_analytic hc (f := fun s => inletPoint n Y G (detune e k s) w)
      (fun s hs => (hf w hw s hs).1) i
  exact orbit_analytic (c := fun _ => plane n (phase e k s)) analyticOnNhd_const
    (f := inletPoint n Y G (detune e k s)) (fun w hw => (hj s hs w hw).1) i

end LeanLibrary.InletOrbitClock
