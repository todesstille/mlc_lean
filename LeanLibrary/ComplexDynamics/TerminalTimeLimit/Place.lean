module

public import LeanLibrary.ComplexDynamics.TerminalTimeLimit.Side

/-! TerminalTimeLimit — Place. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TerminalTimeLimit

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
variable {M : ℝ} {a : ℕ → ℂ}

open LeanLibrary.MovingFlightMarks LeanLibrary.TurnQuotient
open LeanLibrary.ParabolicInfinity
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ} {J : Set ℝ}

open LeanLibrary.HornAttraction LeanLibrary.ScaledHornProjection LeanLibrary.ParabolicReturn

open LeanLibrary.HornReciprocal LeanLibrary.SecondTransitChart LeanLibrary.ReturningHalfPlane
open LeanLibrary.FlightSelection LeanLibrary.OrbitClockIdentity LeanLibrary.PhysicalFlightMarks
variable {c W : ℂ} {v₁ v₂ : ℕ → ℂ}

/-- Limiting physical section as a function of the reciprocal of
the terminal projected mark. -/
def place (Z : ℂ → ℂ) (w : ℂ) := start Z (ReturningHalfPlane.sheet (time w))

theorem inverse_time (w : ℂ) : time (time w) = w := by
  by_cases hw : w = 0
  · simp [hw,time,invertAt]
  unfold time invertAt
  field_simp [HornReciprocal.unit]

theorem identifies_place (hZ : Reference Qzero Z) (hw : (time w).re < 0) :
    place Z w ∈ basin ∧ time (MarkedProjection.mark (place Z w)) = w := by
  obtain ⟨hl,_,hh⟩ := read_sheet hw
  obtain ⟨hu,_,he⟩ := identifies hZ.toParametrization hl.le
  exact ⟨hu,by rw [place,he,hh,inverse_time]⟩

theorem injective (hZ : Reference Qzero Z) : InjOn (place Z) {w | (time w).re < 0} := by
  intro u hu v hv he
  rw [← (identifies_place hZ hu).2,← (identifies_place hZ hv).2,he]

theorem regular_place (hZ : Reference Qzero Z) (hw : (time w).re < 0) :
    AnalyticAt ℂ (place Z) w := by
  have hn : limitCoeff*w ≠ 0 := by
    intro he
    simp [time,invertAt,he] at hw
  have ht : AnalyticAt ℂ time w := (analyticAt_const.mul analyticAt_id).inv hn |>.neg
  have ha := (regular_sheet hw).comp ht
  have hb : AnalyticAt ℂ (start Z) (ReturningHalfPlane.sheet (time w)) := by
    have he : start Z = fun u => 27/16 * Z u + 1/2 := funext (fun u => affine_zero (Z u))
    rw [he]
    exact (analyticAt_const.mul (hZ.analytic _ (read_sheet hw).1.le)).add analyticAt_const
  exact hb.comp (f := ReturningHalfPlane.sheet ∘ time) ha

theorem read_back (h : Data n l C δ Y G) (hu : u ∈ ball (-1:ℂ) δ) (w : ℂ) :
    invertAt (HornReciprocal.scale G u) (readout G u w) = w := by
  have hb := (h.motion.normal.normal _ hu).based.base
  have hn := mul_ne_zero (coeff_ne hb) cv_ne
  rw [readout_eq]
  by_cases hw : w = 0
  · simp [hw,invertAt]
  unfold invertAt
  have h₀ : HornReciprocal.scale G u ≠ 0 := hn
  field_simp

end LeanLibrary.TerminalTimeLimit
