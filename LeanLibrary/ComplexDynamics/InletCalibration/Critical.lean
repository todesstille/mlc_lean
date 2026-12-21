module

public import LeanLibrary.ComplexDynamics.InletCalibration.Count

/-! InletCalibration — Critical. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletCalibration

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

open LeanLibrary.InletOrbitClock

variable {v : ℂ} {r : ℕ}

def Transports (n : ℕ) (D : ℝ) (Y G : ℂ → ℂ → ℂ) (e : ℂ) (k r : ℕ) (K : ℝ) :=
  ∀ s ∈ disc D, ∀ w ∈ inlet K D,
    let a := detune e k s
    (quadraticMap (plane n (phaseOf a)))^[r] (inletPoint n Y G a w) =
      outletPoint n Y G k a w

/-- Identify the two physical sections on the actual critical passage,
allowing different logarithmic representatives on the entering side. -/
theorem critical (g : Frame n l m M C δ Y G v h ρ K D R) (b : Start B K D ρ N)
    (he : e = 1 ∨ e = -1) (hk : N ≤ k) (hs : s ∈ disc D)
    (hr : Transports n D Y G e k r K) :
    let a := phase e k s
    let x := PhysicalFlightMarks.initial n M a
    let c := plane n a
    ∃ (u z w : ℂ) (p d : ℕ), ‖z‖ ≤ R ∧ 1 < w.re ∧ w.re < 3 ∧ z.re+p = w.re+d ∧
        (quadraticMap c)^[p] x = (quadraticMap c)^[d] u ∧
        (quadraticMap c)^[r] u = finalPoint n m M C δ Y G e k s := by
  intro a x c
  let A := detune e k s
  let X := input n m M C δ Y a
  let W := readout G a X
  have ha : a ∈ ball (-1:ℂ) ρ := centered.mpr (b.offset he hk hs)
  have hu := ball_subset_ball g.fits ha
  obtain ⟨hx,hz,hh⟩ := g.x _ ha
  have hp : 0 < K := by linarith [b.level.toBounds.large]
  have hw : W ∈ inlet K D := by
    rw [inlet,mem_closedBall,dist_eq_norm,le_div_iff₀ (by positivity),mul_comm]
    exact hh
  have hf := (g.ports.markings g.data g.fits).base _ (b.offset he hk hs)
  have hid : launch G A W = X := by
    change ParabolicInfinity.transit (base G A)
      (ParabolicInfinity.transit (base G A) (criticalValue*X)) / criticalValue = X
    rw [transit_involution hf,mul_div_cancel_left₀ _ cv_ne]
  obtain ⟨_,hl,hl',hl''⟩ := incomingLog_spec (launch_spec b hw hf).1
  have ht : Reading n l C Y a (inletPoint n Y G A W) (incomingLog (launch G A W)) := by
    refine ⟨0,by simpa using hl.le,?_,by simp [inletPoint,row,A,a,phase]⟩
    simp only [Nat.cast_zero,add_zero]
    linarith [g.room,g.positive,g.norm,(g.data.width_bound hu).1,Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨p,d,hp',hd',hg⟩ := FullTurnLift.equal g.data hu (g.data.read hx) ht
    (by rw [hl'',hid];rfl)
  simp only [Nat.cast_zero,zero_mul] at hp' hd'
  refine ⟨_,_,_,p,d,hz,hl,hl',by linarith,hg,?_⟩
  have ho : outletPoint n Y G k A W = finalPoint n m M C δ Y G e k s := by
    rw [outletPoint,InletOrbitClock.physical,mul_div_cancel_left₀ _ cv_ne,hid]
    rfl
  exact (hr s hs W hw).trans ho

end LeanLibrary.InletCalibration
