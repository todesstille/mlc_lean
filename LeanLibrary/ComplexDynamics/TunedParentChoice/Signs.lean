module

public import LeanLibrary.ComplexDynamics.TunedHeightExclusion.Result

/-! Identify the parent readback for the sign selected by a vertical exit. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TunedParentChoice

open Function Set Filter Metric Topology Complex
open LeanLibrary.PhysicalFlightMarks LeanLibrary.ScaledHornProjection
open LeanLibrary.MovingFlightMarks LeanLibrary.FlightSelection
open LeanLibrary.FullTurnLift LeanLibrary.LiftedHorn LeanLibrary.OuterBridge
open LeanLibrary.RayClock LeanLibrary.TerminalParameters LeanLibrary.ParameterHeight
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions
variable {n l m M N k : ℕ} {C δ h ρ K D R B t : ℝ} {Y G : ℂ → ℂ → ℂ} {v u e : ℂ}

open LeanLibrary.RootPetal LeanLibrary.HyperbolicComponents
open LeanLibrary.LavaursFibers LeanLibrary.ReturningHalfPlane
variable {S : Set ℂ} {c f g : ℂ → ℂ}

open LeanLibrary.OrbitClockIdentity

open LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily LeanLibrary.CriticalShot
open LeanLibrary.FlightClock LeanLibrary.TurnQuotient
variable {s z : ℂ} {F : ℕ → ℝ → ℂ → ℂ}

open LeanLibrary.SatelliteTimeBound
variable {x w y : ℂ}

open LeanLibrary.ForwardSatelliteTime

open LeanLibrary.ExternalEscape LeanLibrary.PeriodicDirections LeanLibrary.PrimaryRayPeriod
open LeanLibrary.UnitFractionOrbit LeanLibrary.RayDescent LeanLibrary.SuccessiveCharts
open LeanLibrary.TunedRayProximity LeanLibrary.PeriodicParameterPair
variable {i j q d η : ℕ} {a : ℝ}

open LeanLibrary.FiniteRayCuts LeanLibrary.CharacteristicGap

open LeanLibrary.SatelliteResidue

open LeanLibrary.PrimaryFlightWindow

open LeanLibrary.SecondPhysicalWindow

open LeanLibrary.SatelliteReadback

open LeanLibrary.BottcherWindow LeanLibrary.OppositeDepths LeanLibrary.TransitWindow
open LeanLibrary.SmallAngularAccess LeanLibrary.CuspChart
variable {T : Set ℂ} {ε θ : ℝ}

open LeanLibrary.PerturbedRayWindow

open LeanLibrary.MandelbrotUniformization LeanLibrary.ParameterLevels
open LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate
variable {τ α β : ℝ} {r : ℕ}

open LeanLibrary.AngularReadback

open LeanLibrary.Tuning LeanLibrary.ExteriorSector LeanLibrary.SharpSecondCap
variable {σ b' : ℝ} {p : ℕ}

open LeanLibrary.TunedHeightExclusion

open LeanLibrary.SecondPhaseCut LeanLibrary.SecondAccessCap
variable {x : ℂ} {X : ℝ} {A L : ℕ}

def scale_ok (q : ℕ) :=
  ∀ u v : ℂ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
    3 * dist u v ≤ (q:ℝ)^3 * dist (plane q u) (plane q v) ∧
    (q:ℝ)^3 * dist (plane q u) (plane q v) ≤ 42 * dist u v

theorem signs {f : ℂ} (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1) (hn : f ≠ e) :
    f = -e ∧ ‖e-f‖ = 2 := by
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> try contradiction
  · rw [sub_neg_eq_add,← two_mul,mul_one];norm_num
  rw [show (-1:ℂ)-1 = -2 by ring];norm_num

theorem separate {f : ℂ} (hq : scale_ok q) (hm : 1 ≤ (m:ℝ))
    (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1)
    (hu : SecondPhaseCut.scaled q m e w ≤ m) (hv : SecondPhaseCut.scaled q m f w ≤ m) :
    f = e := by
  by_contra hn
  have hm₀ := zero_lt_one.trans_le hm
  have he' : ‖e‖ = 1 := by rcases he with rfl|rfl <;> simp
  have hf' : ‖f‖ = 1 := by rcases hf with rfl|rfl <;> simp
  have hl := (hq (e/m) (f/m)
    (by rw [norm_div,he',Complex.norm_natCast,div_le_one hm₀];exact hm)
    (by rw [norm_div,hf',Complex.norm_natCast,div_le_one hm₀];exact hm)).1
  rw [dist_eq_norm,← sub_div,norm_div,(signs he hf hn).2,Complex.norm_natCast] at hl
  have hj := dist_triangle_left (plane q (e/m)) (plane q (f/m)) w
  have hz : (m:ℝ)^2 * (2/(m:ℝ)) = 2 * m := by field_simp
  unfold SecondPhaseCut.scaled at hu hv
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ (q:ℝ)^3 * (m:ℝ)^2)]

theorem marker {f : ℂ} (hq : scale_ok q) (hm : 2 ≤ (m:ℝ))
    (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1)
    (hz : ‖z‖ ≤ (m:ℝ)/2)
    (hu : SecondPhaseCut.scaled q m e (point q m f z) ≤ m) : f = e := by
  by_contra hn
  have he' : ‖e‖ = 1 := by rcases he with rfl|rfl <;> simp
  have hf' : ‖f‖ = 1 := by rcases hf with rfl|rfl <;> simp
  have hd : 1 ≤ ‖(m:ℂ)-z‖ := by
    have hh := norm_sub_norm_le (m:ℂ) z
    rw [Complex.norm_natCast] at hh
    linarith
  have hp := zero_lt_one.trans_le hd
  let u := f/((m:ℂ)-z)
  have hc := hq u (e/m) (by rwa [show u = f/((m:ℂ)-z) from rfl,norm_div,hf',div_le_one hp])
    (by rw [norm_div,he',Complex.norm_natCast,div_le_one (by linarith)];linarith)
  have hh := (LeanLibrary.SecondPhaseBand.phase (by linarith) hu he'
    (u := u) (by unfold SecondPhaseCut.scaled point;linarith
      [mul_le_mul_of_nonneg_left hc.1 (sq_nonneg (m:ℝ))])
    (by unfold SecondPhaseCut.scaled point;linarith
      [mul_le_mul_of_nonneg_left hc.2 (sq_nonneg (m:ℝ))])).2.2.2.trans hu
  have h₀ : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he'];norm_num)
  have hj : (m:ℂ)-e/u = 2*m-z := by
    unfold u
    rw [(signs he hf hn).1,div_div_eq_mul_div]
    field_simp
    ring
  rw [hj] at hh
  have hb := norm_sub_norm_le (2*(m:ℂ)) z
  rw [norm_mul,Complex.norm_natCast,norm_ofNat] at hb
  linarith

end LeanLibrary.TunedParentChoice
