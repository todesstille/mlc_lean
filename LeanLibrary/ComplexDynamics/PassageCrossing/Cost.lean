module

public import LeanLibrary.ComplexDynamics.SignedCriticalChart.Result

/-! The passage stays in the twice slit plane in scaled coordinates. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PassageCrossing
open LeanLibrary.ExteriorCylinder LeanLibrary.SignedFamily LeanLibrary.PetalSaturation
open LeanLibrary.ReflectedChild LeanLibrary.CriticalChartBox LeanLibrary.ReflectedLift
open LeanLibrary.SectorReflection LeanLibrary.SignedOrbit
open LeanLibrary.CalibratedPanel LeanLibrary.CommonPetal LeanLibrary.FamilyReturn
open LeanLibrary.CriticalChartStep LeanLibrary.ExteriorStep
open scoped ComplexConjugate
open LeanLibrary.ChildOverlap
open LeanLibrary.ChildLift
open LeanLibrary.PanelCalibration
open LeanLibrary.PanelDisplacement LeanLibrary.LocatedReturn LeanLibrary.MarkedAtlas

open LeanLibrary.PerturbedAtlas LeanLibrary.AnalyticSelection

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.PhysicalFlight LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q E : Label → ℂ → ℂ} {i j : Label} {H : ℝ} {S : Label → Set ℂ}

variable {V : Set ℂ} {l : ℕ} {K : ℝ}

variable {φ : ℂ → ℂ}
variable {Y : ℂ → ℂ} {A : Set ℂ} {P : ℝ}
variable {S₀ : Set ℂ} {G : ℂ → ℂ}
variable {g j f : ℂ → ℂ}

variable {d : Profile} {C δ μ : ℝ} {L : (ℂ → ℂ) → ℂ → ℂ} {O T : Operator} {i : ℂ}

/-- Halve the coefficient of the terminal distance. The additional constant
fits into the same reserve as for the forward obstruction test. -/
theorem late_cost (hb : ‖b‖ ≤ 10^12) (hv : 1 ≤ ‖v-a⁻¹‖)
    (hu : 2*‖v-a⁻¹‖ ≤ ‖a⁻¹‖) :
    ‖time b a v - v‖ ≤ ‖v-a⁻¹‖/2 + surcharge + 10^12 := by
  have hl := norm_sub_norm_le a⁻¹ v
  rw [norm_sub_rev] at hl
  have ht := norm_sub_norm_le v a⁻¹
  have he := log_ratio (z := v) (w := a⁻¹) (L := 2) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hc : 10^12 * ‖Complex.log (a⁻¹-v)‖ ≤
      ‖v-a⁻¹‖/2 + 10^12 * (Real.log (10^12) + 1 + Real.pi) := by
    have hp : 0 < ‖a⁻¹-v‖ := by rw [norm_sub_rev]; linarith
    have hg := Real.log_le_sub_one_of_pos
      (div_pos hp (by norm_num : (0:ℝ) < 2*10^12))
    rw [Real.log_div hp.ne' (by norm_num),Real.log_mul (by norm_num) (by norm_num)] at hg
    have hx := norm_le_abs_re_add_abs_im (Complex.log (a⁻¹-v))
    rw [Complex.log_re,Complex.log_im,abs_of_nonneg
      (Real.log_nonneg (by rwa [norm_sub_rev] : 1 ≤ ‖a⁻¹-v‖))] at hx
    have ha : |(a⁻¹-v).arg| ≤ Real.pi :=
      abs_le.mpr ⟨(neg_pi_lt_arg _).le,arg_le_pi _⟩
    rw [norm_sub_rev v]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [time,sub_sub_cancel_left,norm_neg,norm_mul,add_sub_right_comm]
  refine (mul_le_mul hb (norm_add_le _ _) (norm_nonneg _) (by norm_num)).trans ?_
  unfold surcharge
  linarith

end LeanLibrary.PassageCrossing
