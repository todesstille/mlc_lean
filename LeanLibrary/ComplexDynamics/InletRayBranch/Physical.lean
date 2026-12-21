module

public import LeanLibrary.ComplexDynamics.InletRayBranch.Branch

/-! InletRayBranch — Physical. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletRayBranch

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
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

open LeanLibrary.ScaledHornProjection LeanLibrary.ParabolicReturn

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

open LeanLibrary.InletCalibration

variable {L : ℝ} {u₀ : ℂ → ℂ} {r' : ℕ}

open LeanLibrary.InletHeightGap

open LeanLibrary.DoublePassageDelay

open LeanLibrary.SymmetricDrift LeanLibrary.RotatedPolygon LeanLibrary.FullTurnShadow
variable {v : ℂ}

open LeanLibrary.InletReversal

variable {W₀ : ℂ → ℝ → ℂ}

/-- The inverse branch lands on the original dynamical ray after one
bounded adjustment. The same iterate r is used for the entire lift. -/
theorem Lift.physical (hW : Lift n m C δ Y G v e k K D h W₀)
    (g : Frame n l m M C δ Y G v h ρ (64*K) D R) (b : Start B K D ρ N)
    (he : e = 1 ∨ e = -1) (hk : N ≤ k) (hr : Transports n D Y G e k r' K)
    (hs : s ∈ slab K D) (ht : t ∈ interval n h) :
    let a := detune e k s
    let u := phaseOf a
    let c := plane n u
    let x := inletPoint n Y G a (W₀ s t)
    ∃ j : ℕ, (j:ℝ) < R+m ∧
      (quadraticMap c)^[j+r'] x = (quadraticMap c)^[m] (goal n v u t) := by
  intro a u c x
  have ha := (reserve b hs).1
  have hu : u ∈ ball (-1:ℂ) ρ := centered.mpr (b.offset he hk ha)
  have hg := relax (by linarith [b.large]) g
  have hf := (hg.ports.markings g.data g.fits).base _ (b.offset he hk ha)
  let y := endpointMark G e k s (W₀ s t)
  let w := ReturningHalfPlane.sheet y
  have hh : readout G u y = readout G u (output n m C δ Y v u t) := hW.solves _ hs _ ht
  have hy : y = output n m C δ Y v u t := by
    apply mul_left_cancel₀ cv_ne
    have hc := congrArg (transit (base G a)) hh
    unfold readout at hc
    exact (transit_involution hf _).symm.trans (hc.trans (transit_involution hf _))
  have hw : y.re < 0 := (aim hg b he hk ha (hW.member _ hs _ ht)).1
  obtain ⟨hl,hu',hv⟩ := read_sheet hw
  obtain ⟨⟨z,hz,_,he₁⟩,hb,_⟩ := g.y _ hu _ ht
  have hturn : turn z = turn w := (printed g.data hz he₁).symm.trans (hy.symm.trans hv.symm)
  obtain ⟨j,hj,hj'⟩ := ForwardSatelliteTime.delay g.data hz hl hu' hturn
  refine ⟨j,?_,?_⟩
  · have h₀ := congrArg Complex.re hj
    rw [add_re,natCast_re] at h₀
    have h₁ := (re_le_norm _).trans hb
    rw [g.data.value hz he₁,sub_re,natCast_re] at h₁
    linarith
  have h₂ : (quadraticMap c)^[r'] x = row n Y u w := hr _ ha _ (hW.member _ hs _ ht)
  rw [iterate_add_apply,h₂]
  exact hj'.trans he₁

end LeanLibrary.InletRayBranch
