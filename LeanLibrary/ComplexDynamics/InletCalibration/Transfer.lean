module

public import LeanLibrary.ComplexDynamics.InletCalibration.Calibrate

/-! InletCalibration — Transfer. -/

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

def endpointMark (G : ℂ → ℂ → ℂ) (e : ℂ) (k : ℕ) (s w : ℂ) :=
  route G k (detune e k s) w / criticalValue

def sectionPoint (n : ℕ) (Y G : ℂ → ℂ → ℂ) (e : ℂ) (k : ℕ) (s w : ℂ) :=
  outletPoint n Y G k (detune e k s) w

/-- This comparison applies to arbitrary physical representatives
of the incoming mark. No escape hypothesis is needed. -/
theorem transfer (g : Frame n l m M C δ Y G v h ρ K D R) (b : Start B K D ρ N)
    (he : e = 1 ∨ e = -1) (hk : N ≤ k) (hs : s ∈ disc D)
    (hr : Transports n D Y G e k r K)
    (hx : Reading n l C Y (phase e k s) x z)
    (hw : readout G (phase e k s) (turn z) ∈ inlet K D) :
    let a := phase e k s
    let w := readout G a (turn z)
    let L := (incomingLog (turn z)).re
    1 < L ∧ L < 3 ∧ ∃ i j : ℕ, z.re+i = L+j+(r:ℝ) ∧
      (quadraticMap (plane n a))^[i] x =
        (quadraticMap (plane n a))^[j] (sectionPoint n Y G e k s w) := by
  intro a w L
  let A := detune e k s
  have ha : a ∈ ball (-1:ℂ) ρ := centered.mpr (b.offset he hk hs)
  have hu := ball_subset_ball g.fits ha
  have hf := (g.ports.markings g.data g.fits).base _ (b.offset he hk hs)
  have hid : launch G A w = turn z := by
    change ParabolicInfinity.transit (base G A)
      (ParabolicInfinity.transit (base G A) (criticalValue*turn z)) / criticalValue = turn z
    rw [transit_involution hf,mul_div_cancel_left₀ _ cv_ne]
  have hp : 0 < (launch G A w).re := (launch_spec b hw hf).1
  rw [hid] at hp
  obtain ⟨_,hl,hl',hl''⟩ := incomingLog_spec hp
  have ht : Reading n l C Y a (inletPoint n Y G A w) (incomingLog (turn z)) := by
    refine ⟨0,by simpa using hl.le,?_,?_⟩
    · simp only [Nat.cast_zero,add_zero]
      linarith [g.room,g.positive,g.norm,(g.data.width_bound hu).1,Nat.cast_nonneg (α := ℝ) m]
    rw [inletPoint,hid]
    simp [row,A,a,phase]
  obtain ⟨p,d,hp',hd',hg⟩ := FullTurnLift.equal g.data hu hx ht hl''.symm
  simp only [Nat.cast_zero,zero_mul] at hp' hd'
  refine ⟨hl,hl',r+p,d,?_,?_⟩
  · rw [Nat.cast_add];unfold L;linarith
  rw [iterate_add_apply,hg,← iterate_add_apply,add_comm r d,iterate_add_apply]
  exact congrArg ((quadraticMap (plane n a))^[d]) (hr s hs w hw)

theorem aim (g : Frame n l m M C δ Y G v h ρ K D R) (b : Start B K D ρ N)
    (he : e = 1 ∨ e = -1) (hk : N ≤ k) (hs : s ∈ disc D) (hw : w ∈ inlet K D) :
    let a := phase e k s
    (endpointMark G e k s w).re < 0 ∧
      ‖readout G a (endpointMark G e k s w) - ((D:ℂ)+s)‖ ≤ D/1024 := by
  intro a
  have hf := (g.ports.markings g.data g.fits).base _ (b.offset he hk hs)
  refine ⟨(signs g b he hk hs hw).2,?_⟩
  rw [endpointMark,readout,mul_div_cancel₀ _ cv_ne]
  apply SecondTransitChart.accuracy b.level (b.time k hk) he hs hf
  rw [transit_involution hf]
  exact (inside b hw).1

end LeanLibrary.InletCalibration
