module

public import LeanLibrary.ComplexDynamics.InletReversal.Translation

/-! InletReversal — Inverse. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletReversal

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

open LeanLibrary.MovingPhase

/-- An inverse on a disk of targets. The error uses the actual
translation defect, not the radius of the domain. -/
structure Reverse (F : ℂ → ℂ) (c s : ℂ) (r E : ℝ) (g : ℂ → ℂ) : Prop where
  continuous : ContinuousOn g (closedBall (c+s) (r/8))
  analytic : AnalyticOnNhd ℂ g (ball (c+s) (r/8))
  solves : ∀ y ∈ closedBall (c+s) (r/8), g y ∈ closedBall c (2*r) ∧ F (g y) = y
  unique : ∀ y ∈ closedBall (c+s) (r/8), ∀ z ∈ closedBall c (2*r), F z = y → z = g y
  close : ∀ y ∈ closedBall (c+s) (r/8), ‖g y-(y-s)‖ ≤ E

theorem reverse_exists {F : ℂ → ℂ} {E : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ F (closedBall c (2*r)))
    (he : ∀ z ∈ closedBall c (2*r), ‖F z-(z+s)‖ ≤ E) (hE : E ≤ r/8) :
    ∃ g, Reverse F c s r E g := by
  let A := closedBall (c+s) (r/8)
  let H := fun y z => z-F z+y
  have hh (y : ℂ) (hy : y ∈ A) : Small (H y) c (r/2) := by
    refine ⟨by positivity,?_,?_⟩
    · have hsub : closedBall c (2*(r/2)) ⊆ closedBall c (2*r) :=
        closedBall_subset_closedBall (by linarith)
      exact (analyticOnNhd_id.sub (hf.mono hsub)).add analyticOnNhd_const
    intro z hz
    have hg := he z (closedBall_subset_closedBall (by linarith : 2*(r/2) ≤ 2*r) hz)
    have hu := mem_closedBall.mp hy
    rw [dist_eq_norm] at hu ⊢
    rw [show H y z-c = y-(c+s)-(F z-(z+s)) by unfold H;ring]
    exact (norm_sub_le_of_le hu hg).trans (by linarith)
  obtain ⟨g,hg⟩ := select (A := fun _ => c) hh
  have ha : AnalyticOnNhd ℂ (uncurry H) (tube (fun _ => c) A (r/2)) := by
    intro p hp
    have hz : p.2 ∈ closedBall c (2*r) :=
      closedBall_subset_closedBall (by linarith : r/2 ≤ 2*r) hp.2
    exact (analyticAt_snd.sub ((hf _ hz).comp (f := Prod.snd) analyticAt_snd)).add analyticAt_fst
  have hs (y : ℂ) (hy : y ∈ A) : g y ∈ closedBall c (2*r) ∧ F (g y) = y := by
    refine ⟨closedBall_subset_closedBall (by linarith : r/2 ≤ 2*r) (hg.mem hy),?_⟩
    have hx : g y - F (g y) + y = g y := hg.equation y hy
    linear_combination -hx
  refine ⟨g,hg.continuous continuousOn_const ha.continuousOn,?_,hs,?_,?_⟩
  · rw [← interior_closedBall (c+s) (show r/8 ≠ 0 by positivity)]
    exact hg.analytic continuousOn_const ha
  · intro y hy z hz hzy
    apply hg.unique y hy z
    · rw [mem_closedBall,dist_eq_norm]
      have ht := he z hz
      rw [hzy] at ht
      have hu := mem_closedBall.mp hy
      rw [dist_eq_norm] at hu
      rw [show z-c = y-(c+s)-(y-(z+s)) by ring]
      exact (norm_sub_le_of_le hu ht).trans (by linarith)
    unfold H
    rw [hzy,sub_add_cancel]
  intro y hy
  have ht := he _ (hs y hy).1
  rw [(hs y hy).2] at ht
  rw [show g y-(y-s) = -(y-(g y+s)) by ring,norm_neg]
  exact ht

end LeanLibrary.InletReversal
