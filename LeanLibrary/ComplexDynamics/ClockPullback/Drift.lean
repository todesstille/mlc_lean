module

public import LeanLibrary.ComplexDynamics.ProjectedBand.Result

/-! Preserving a complex external coordinate across a long transit. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ClockPullback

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

open LeanLibrary.InletRayBranch

open LeanLibrary.DynamicalRays LeanLibrary.HighRayLevels LeanLibrary.UpperRayContinuity
open LeanLibrary.ExternalEscape LeanLibrary.ParameterRays LeanLibrary.RayExceptions
open LeanLibrary.PeriodicDirections LeanLibrary.RayDescent LeanLibrary.FlightClock
variable {c₀ x₀ y₀ : ℂ → ℂ} {b₁ : ℂ} {q : ℕ}

open LeanLibrary.InletRayIdentity

open LeanLibrary.PrimaryFlightWindow
variable {W₀ : ℂ → ℝ → ℂ}

open LeanLibrary.ExternalBand
open LeanLibrary.ProjectedBand
variable {τ : ℝ}

/-- A fixed cost independent of the window scale or either period. -/
def budget (B : ℝ) := B+1+errInf*QuantitativeInverse.radius

theorem drift_one (b : Start B K D ρ N) (he : e = 1 ∨ e = -1)
    (hk : N ≤ k) (hs : s ∈ disc D)
    (hf : f ∈ baseClass) (hw : w ∈ inlet K D) :
    let a := detune e k s
    ‖transit f (twist f (turn a) (transit f w)) - w‖ ≤ budget B := by
  intro a
  have ha := (b.time k hk).window b.level he (disc_iff.mp hs)
  have hK := b.level.toBounds.unit
  have hB := b.level.ctrl.bound
  have hD := ha.deep
  have hw' := (InletOrbitClock.inside b hw).2.1
  have hu := norm_le_norm_sub_add w (D:ℂ)
  have hl := norm_sub_norm_le (D:ℂ) w
  rw [Complex.norm_real,Real.norm_of_nonneg (by linarith)] at hu hl
  rw [norm_sub_rev] at hl
  have hp : path f a (transit f w) 0 = w := by rw [path_zero,transit_involution hf]
  have hi : 0 < k := by exact_mod_cast ha.rot.pos
  have hz : D ≤ 2*K*‖path f a (transit f w) 0‖ := by
    rw [hp]
    nlinarith [norm_nonneg w]
  obtain ⟨hn,hr,_⟩ := radius_input ha hi hf b.level.localSize hK hz
  let y := turn a * transit f w
  change y ≠ 0 at hn
  change ‖y‖ < QuantitativeInverse.radius at hr
  have hY : transit f y = turn (-a)*w := by
    have hh := ReciprocalFlight.shift f a (transit f w) 0
    rw [hp] at hh
    rw [minus_turn]
    change w = turn a ^ (0+1) * transit f y at hh
    rw [pow_one] at hh
    exact (inv_mul_eq_iff_eq_mul₀ (turns_nz a)).mpr hh |>.symm
  have hd : D*‖a‖ ≤ 1/100 := ha.small
  have hmet := ha.ctrl.small (z := -a) (by rw [norm_neg];nlinarith [norm_nonneg a])
  rw [norm_neg] at hmet
  have hmov : ‖transit f y - w‖ ≤ B := by
    rw [hY,← sub_one_mul,norm_mul]
    refine (mul_le_mul_of_nonneg_right hmet (norm_nonneg w)).trans ?_
    rw [mul_right_comm]
    exact mul_le_of_le_one_left (by linarith) (by nlinarith [norm_nonneg a])
  have herr := (infinity_error hf hr.le hn).2
  have hone : ‖transit f (f y) - transit f y‖ ≤ errInf*QuantitativeInverse.radius+1 := by
    have he := norm_le_norm_sub_add (transit f (f y)-transit f y) 1
    rw [norm_one] at he
    linarith [mul_le_mul_of_nonneg_left hr.le (show 0 ≤ errInf by norm_num [errInf])]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (transit f y) _).trans
    ((add_le_add hone hmov).trans (by unfold budget; linarith))

end LeanLibrary.ClockPullback
