module

public import LeanLibrary.ComplexDynamics.InletRayBranch.Regularity

/-! InletRayBranch — Selection. -/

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

open LeanLibrary.MovingPhase

/-- Picard iteration along graphs gives analytic dependence on the
parameter without a joint extension across the two closed disks. -/
theorem analytic_solution {F : ℂ → ℂ → ℂ} {g : ℂ → ℂ}
    (h : Selection F (fun _ => c) S r g)
    (hf : ∀ s ∈ S, ∀ U : ℂ → ℂ, AnalyticAt ℂ U s → U s ∈ closedBall c r →
      AnalyticAt ℂ (fun a => F a (U a)) s) :
    AnalyticOnNhd ℂ g (interior S) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_interior
  have hc : ∀ w ∈ interior S, c ∈ closedBall c r :=
    fun w hw => mem_closedBall_self (h.local_map w (interior_subset hw)).pos.le
  have hu := h.limit (f := fun _ => c) interior_subset hc
  apply hu.tendstoLocallyUniformlyOn.differentiableOn _ isOpen_interior
  apply Eventually.of_forall
  intro n
  apply AnalyticOnNhd.differentiableOn
  induction n with
  | zero => exact fun _ _ => analyticAt_const
  | succ n ih =>
    intro s hs
    simp only [iterate_succ_apply']
    exact hf _ (interior_subset hs) _ (ih _ hs) (h.approx (interior_subset hs) (hc s hs) n).1

def branch (n m : ℕ) (C δ : ℝ) (Y G : ℂ → ℂ → ℂ) (v e : ℂ) (k : ℕ)
    (s : ℂ) (t : ℝ) (w : ℂ) := w - mapTime G e k s w + target n m C δ Y G v e k s t

theorem small (g : Frame n l m M C δ Y G v h ρ (64*K) D R) (b : Start B K D ρ N)
    (he : e = 1 ∨ e = -1) (hk : N ≤ k) (hl : late B D k)
    (hd : 9*loss K+2 ≤ D/(8*K)/8) (hs : s ∈ slab K D) (ht : t ∈ interval n h) :
    Small (branch n m C δ Y G v e k s t) D (D/(8*K)) := by
  have hg := relax (by linarith [b.large]) g
  have hk' : 0 < K := by linarith [b.level.toBounds.unit]
  have hD : 0 < D := by linarith [b.large]
  have hh : closedBall (D:ℂ) (2*(D/(8*K))) = inlet K D := by
    unfold inlet
    rw [show 2*(D/(8*K)) = D/(4*K) by ring]
  refine ⟨by positivity,?_,?_⟩
  · rw [hh]
    exact (analyticOnNhd_id.sub (InletReversal.analytic hg b he hk
      (reserve b hs).1)).add analyticOnNhd_const
  intro w hw
  rw [hh] at hw
  have hy := mem_closedBall.mp (aims g b he hk hs ht)
  rw [dist_eq_norm] at hy ⊢
  have ha := translation hg b he hk (reserve b hs).1 hw hl
  rw [show branch n m C δ Y G v e k s t w - D =
    target n m C δ Y G v e k s t - (D+s) - (mapTime G e k s w-(w+s)) by unfold branch;ring]
  exact (norm_sub_le_of_le hy ha).trans (by linarith [show 0 < D/(8*K) by positivity])

end LeanLibrary.InletRayBranch
