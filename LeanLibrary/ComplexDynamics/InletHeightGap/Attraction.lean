module

public import LeanLibrary.ComplexDynamics.InletHeightGap.Passage

/-! InletHeightGap — Attraction. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletHeightGap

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

open LeanLibrary.InletCalibration

variable {L : ℝ} {u₀ : ℂ → ℂ} {r' : ℕ}

/-- Attraction refers to the projected mark, while all finite
unprojected Lavaurs iterates must remain defined in the basin. -/
def attracted (x : ℂ) :=
  (∀ j : ℕ, (lavaurs (-1))^[j] x ∈ basin) ∧
  Tendsto (fun j : ℕ => MarkedProjection.mark ((lavaurs (-1))^[j] x)) atTop (𝓝 0)

theorem approaches (hx : attracted x) (hK : 0 < K) :
    ∀ᶠ j : ℕ in atTop, (lavaurs (-1))^[j] x ∈ zone K j := by
  let m := fun j : ℕ => MarkedProjection.mark ((lavaurs (-1))^[j] x)
  have ht : Tendsto m atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨hx.2,
    Eventually.of_forall (fun n => show m n ∈ ({0} : Set ℂ)ᶜ from turns_nz _)⟩
  have hh := OppositeDepths.linear (g := fun j (_ : Unit) => time (m j))
    (fun _ => continuous_const) (fun ε hε => ?_) (show 0 < 4*K by positivity)
  · filter_upwards [hh,eventually_gt_atTop 0] with j hj hj'
    refine ⟨hx.1 j,?_⟩
    rw [inlet,interior_closedBall _ (by positivity),mem_ball,dist_eq_norm,
      lt_div_iff₀ (by positivity),mul_comm,ofReal_natCast]
    exact hj ()
  filter_upwards [Metric.tendsto_nhds.mp (movement.comp ht) ε hε] with n hn v
  have hs := hx.1 (n+1)
  rw [iterate_succ_apply'] at hs
  have he : full (m n) = m (n+1) := by
    unfold m
    rw [PeriodicAnchor.projected_step hs,iterate_succ_apply']
  change dist (time (full (m n))-time (m n)) 1 < ε at hn
  rw [he,dist_eq_norm] at hn
  exact hn

variable {P₀ : ℕ → ℕ} {E W V₀ : ℕ → ℂ}

theorem limit_phase (hp : Tendsto P₀ atTop atTop)
    (he : ∀ᶠ i in atTop, E i = 1 ∨ E i = -1)
    (hw : ∀ᶠ i in atTop, ‖W i‖ ≤ (M:ℝ)/4) :
    Tendsto (fun i => TerminalHeightTransfer.first (P₀ i) (E i) (W i)) atTop (𝓝 (-1)) := by
  let S₀ := fun i => W i - 2*(M:ℂ)
  have hh : ∀ᶠ i in atTop, S₀ i ∈ disc M := by
    filter_upwards [hw] with i hi
    apply disc_iff.mpr
    simpa [S₀] using hi
  exact (first_limit hp hh he).congr (by intro i;simp [TerminalHeightTransfer.center,S₀])

end LeanLibrary.InletHeightGap
