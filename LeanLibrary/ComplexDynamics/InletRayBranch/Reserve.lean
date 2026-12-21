module

public import LeanLibrary.ComplexDynamics.InletReversal.Result

/-! Pull a full external fundamental interval back through the long passage. -/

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

/-- A stronger precision request leaves enough space to reverse a
complete height interval, including its two ends. -/
theorem relax (hd : 0 ≤ D) (g : Frame n l m M C δ Y G v h ρ (64*K) D R) :
    Frame n l m M C δ Y G v h ρ K D R := by
  refine ⟨g.data,g.positive,g.pos,g.fits,g.room,g.norm,g.angle,g.ht,g.free,?_,?_⟩
  · intro u hu
    obtain ⟨hx,hh,ht⟩ := g.x _ hu
    exact ⟨hx,hh,by linarith⟩
  intro u hu t ht
  obtain ⟨hx,hh,hm,hb⟩ := g.y _ hu _ ht
  exact ⟨hx,hh,hm,by linarith⟩

def slab (K D : ℝ) := closedBall (-2*(D:ℂ)) (D/(256*K))

def target (n m : ℕ) (C δ : ℝ) (Y G : ℂ → ℂ → ℂ) (v e : ℂ) (k : ℕ) (s : ℂ) (t : ℝ) :=
  let u := phase e k s
  readout G u (output n m C δ Y v u t)

theorem reserve (b : Start B K D ρ N) (hs : s ∈ slab K D) :
    s ∈ disc D ∧ ‖s+2*D‖ ≤ D/(256*K) := by
  have hp := b.level.toBounds.unit
  have hd : 0 < D := by linarith [b.large]
  have hh : ‖s+2*D‖ ≤ D/(256*K) := by simpa [slab,mem_closedBall,dist_eq_norm] using hs
  refine ⟨disc_iff.mpr (hh.trans ?_),hh⟩
  gcongr;linarith

theorem aims (g : Frame n l m M C δ Y G v h ρ (64*K) D R) (b : Start B K D ρ N)
    (he : e = 1 ∨ e = -1) (hk : N ≤ k) (hs : s ∈ slab K D) (ht : t ∈ interval n h) :
    target n m C δ Y G v e k s t ∈ closedBall ((D:ℂ)+s) (D/(8*K)/8) := by
  have hp := b.level.toBounds.unit
  have hu : phase e k s ∈ ball (-1:ℂ) ρ := centered.mpr (b.offset he hk (reserve b hs).1)
  have hh : ‖target n m C δ Y G v e k s t + D‖ ≤ D/(256*K) := by
    rw [le_div_iff₀ (by linarith : 0 < 256*K),mul_comm,show 256*K = 4*(64*K) by ring]
    exact (g.y _ hu _ ht).2.2.2
  rw [mem_closedBall,dist_eq_norm]
  generalize target n m C δ Y G v e k s t = y at *
  rw [show y-(D+s) = y+D-(s+2*D) by ring]
  have hr : D/(8*K)/8 = 4*(D/(256*K)) := by ring
  exact (norm_sub_le_of_le hh (reserve b hs).2).trans (by linarith [norm_nonneg (y+(D:ℂ))])

end LeanLibrary.InletRayBranch
