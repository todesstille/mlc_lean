module

public import LeanLibrary.ComplexDynamics.DoublePassageDelay.Result

/-! Uniform inversion of a long passage at fixed parameter. -/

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

/-- For fixed chart size these two requirements just raise the
threshold of the second period. Neither one involves the first. -/
def late (B D : ℝ) (k : ℕ) :=
  24*B^3*D^2 ≤ k ∧ 12*B*D^2 ≤ k

theorem eventually_late (B D : ℝ) : ∀ᶠ k in atTop, late B D k :=
  ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _))

theorem rotation (h : RotatedPolygon.Window D B k a₁ s) (ht : late B D k) :
    ‖turn a₁ ^ k - 1‖ * (2*D) ≤ 1 := by
  have hb := h.ctrl.bound
  have hd := h.deep
  have hk := h.rot.pos
  rw [h.rot.period]
  have hs : ‖s*a₁‖ ≤ 3*D*‖a₁‖ := by rw [norm_mul];gcongr;exact h.shift_norm
  have ha := (h.ctrl.small (show ‖s*a₁‖ ≤ 2 by linarith [h.small])).trans
    (mul_le_mul_of_nonneg_right (hs.trans
      (mul_le_mul_of_nonneg_left h.rot.rate (by linarith))) (by linarith))
  refine (mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ 2*D)).trans ?_
  rw [show 3*D*(2*(k:ℝ)⁻¹)*B*(2*D) = (12*B*D^2)/k by ring,
    div_le_iff₀ (by positivity),one_mul]
  exact ht.2

def mapTime (G : ℂ → ℂ → ℂ) (e : ℂ) (k : ℕ) (s w : ℂ) :=
  readout G (phase e k s) (endpointMark G e k s w)

theorem translation (g : Frame n l m M C δ Y G v h ρ K D R) (b : Start B K D ρ N)
    (he : e = 1 ∨ e = -1) (hk : N ≤ k) (hs : s ∈ disc D) (hw : w ∈ inlet K D)
    (ht : late B D k) :
    ‖mapTime G e k s w - (w+s)‖ ≤ 9 * loss K + 2 := by
  let a := detune e k s
  let f := base G a
  have hf : f ∈ baseClass := (g.ports.markings g.data g.fits).base _ (b.offset he hk hs)
  have hh := (b.time k hk).window b.level he (disc_iff.mp hs)
  have hp := hh.rot.pos
  have hx : 4*K * ‖transit f (transit f w) - D‖ ≤ D := by
    rw [transit_involution hf]
    exact (inside b hw).1
  have hr := (ReciprocalFlight.flight b.level hh hf hx).2
  rw [transit_involution hf] at hr
  let y := mapTime G e k s w
  have hy : y = transit f (route G k a w) := by
    unfold y mapTime endpointMark readout
    rw [mul_div_cancel₀ _ cv_ne];rfl
  have ha : ‖turn a ^ k * y - (w+s)‖ ≤ 9 * loss K + 1 := by
    rw [hy]
    exact hr.trans (add_le_add_right
      (by rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul];exact ht.1) _)
  have ht' : ‖y‖ ≤ 2*D := by
    have hc : ‖y - ((D:ℂ)+s)‖ ≤ D/1024 := (aim g b he hk hs hw).2
    have h₁ := norm_sub_le (s+2*D) (D:ℂ)
    rw [show s+2*D-D = (D:ℂ)+s by ring,Complex.norm_real,Real.norm_of_nonneg
      (by linarith [b.large])] at h₁
    linarith [disc_iff.mp hs,norm_le_norm_sub_add y ((D:ℂ)+s),b.large]
  have h₀ : ‖(turn a ^ k - 1)*y‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left ht' (norm_nonneg _)).trans (rotation hh ht)
  change ‖y - (w+s)‖ ≤ _
  rw [show y - (w+s) = turn a^k*y - (w+s) - (turn a^k-1)*y by ring]
  exact (norm_sub_le_of_le ha h₀).trans (by linarith)

end LeanLibrary.InletReversal
