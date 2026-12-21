module

public import LeanLibrary.ComplexDynamics.PassageCrossing.Cost

/-! PassageCrossing — Rays. -/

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

variable {p : ℝ}

theorem ray_position (b : LiftPassage.Range a R D) (c : Rough R n z v)
    (he : v = (p:ℂ)*a⁻¹) : 0 < p := by
  by_contra! hp
  have hm := mul_nonpos_of_nonpos_of_nonneg hp (show 0 ≤ a⁻¹.re by linarith [b.real])
  have hy : |v.im| ≤ -v.re := by
    simp only [he,mul_re,mul_im,ofReal_im,ofReal_re,zero_mul,sub_zero,add_zero,abs_mul,abs_of_nonpos hp]
    nlinarith [mul_le_mul_of_nonneg_left b.height (neg_nonneg.mpr hp)]
  have hv : v.re ≤ 0 := by simpa only [he,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using hm
  have ht := c.vertical 0
  simp only [zero_im,sub_zero,abs_zero] at ht
  linarith [(abs_le.mp c.x).1,b.offset,b.large,Nat.cast_nonneg (α := ℝ) n]

theorem late_ray (b : LiftPassage.Range a R D) (c : Rough R n z v)
    (hn : (n:ℝ) ≤ a⁻¹.re) (he : v = (p:ℂ)*a⁻¹) (hp : 1 ≤ p) :
    2*‖v-a⁻¹‖ ≤ ‖a⁻¹‖ ∧ |z.im| * ‖a‖ ≤ 6 ∧ ‖v-a⁻¹‖/2 ≤ v.re - a⁻¹.re := by
  have hx : v.re = p*a⁻¹.re := by simp [he,mul_re]
  have hy : |v.im| ≤ v.re := by
    simp only [he,mul_re,mul_im,ofReal_im,ofReal_re,zero_mul,sub_zero,add_zero,
      abs_mul,abs_of_nonneg (show 0 ≤ p by linarith)]
    exact mul_le_mul_of_nonneg_left b.height (by linarith)
  have ht := c.vertical 0
  simp only [zero_im,sub_zero,abs_zero] at ht
  have hz : |z.im| ≤ 6*‖a⁻¹‖ := by
    linarith [(abs_le.mp c.x).2,b.width,b.real,le_abs_self a⁻¹.re,abs_re_le_norm a⁻¹]
  have hu : p ≤ 3/2 := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < a⁻¹.re by linarith [b.real])
    linarith [(abs_le.mp c.x).2,b.width,b.real]
  have hr : ‖v-a⁻¹‖ = (p-1)*‖a⁻¹‖ := by
    rw [he,← sub_one_mul, norm_mul, ← ofReal_one,← ofReal_sub,norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hp)]
  rw [hr]
  refine ⟨?_,?_,?_⟩
  · nlinarith [norm_nonneg a⁻¹]
  · have hl := mul_le_mul_of_nonneg_right hz (norm_nonneg a)
    rwa [mul_assoc,norm_inv,inv_mul_cancel₀ (norm_ne_zero_iff.mpr b.sector.1),mul_one] at hl
  · linarith [mul_le_mul_of_nonneg_left b.length (sub_nonneg.mpr hp)]

end LeanLibrary.PassageCrossing
