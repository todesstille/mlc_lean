module

public import LeanLibrary.ComplexDynamics.PassageCrossing.Crossing

/-! PassageCrossing — Slope. -/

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

theorem transverse (b : Passage h a D R ρ W) (c : Chain h a W z u n)
    (hn : (n:ℝ) ≤ a⁻¹.re) (hp : 0 ≤ ρ) :
    |(u n).re| ≤ 2*a⁻¹.re + 2*ρ*|(u n).im| := by
  have hr := b.range
  have hm := b.control
  have hy := (rough hm c).vertical 0
  simp only [zero_im,sub_zero,abs_zero] at hy
  have hs := hm.start.slope
  have hu : weight z ≤ 2*|(u n).im| + a⁻¹.re := by
    unfold weight
    linarith [hr.real,abs_nonneg (u n).im,norm_le_abs_re_add_abs_im z,re_strip c.mem]
  have hw := mem_closedBall.mp (hm.start.chart.displacement _ c.mem)
  rw [dist_eq_norm] at hw
  have hh := abs_le.mp ((abs_re_le_norm _).trans (hw.trans (mul_le_mul_of_nonneg_left hu hp)))
  have ht := abs_le.mp ((abs_re_le_norm _).trans (LiftPassage.displacement c))
  simp only [sub_re,add_re,ofReal_re,natCast_re] at hh ht
  have hk := mul_le_mul_of_nonneg_right hs (show 0 ≤ a⁻¹.re by linarith [hr.real])
  rw [abs_le]
  constructor <;> linarith [hr.width,hr.real,hr.offset,hr.large,
    (abs_le.mp (re_strip c.mem)).1,(abs_le.mp (re_strip c.mem)).2,Nat.cast_nonneg (α := ℝ) n]

theorem scale_transverse (b : LiftPassage.Range a R D)
    (hp : 0 ≤ ρ) (hr : ρ ≤ 1/32) (ht : |a⁻¹.im| ≤ ρ*a⁻¹.re)
    (he : |v.re| ≤ 2*a⁻¹.re + 2*ρ*|v.im|) :
    |(a*v).re| ≤ 3+4*ρ*|(a*v).im| := by
  let x := a*v
  have hq : 0 < a⁻¹.re := by linarith [b.real]
  have hh : a⁻¹*x = v := inv_mul_cancel_left₀ b.sector.1 v
  have hx := abs_add_le (a⁻¹.re*x.im) (a⁻¹.im*x.re)
  rw [← mul_im,hh,abs_mul,abs_mul,abs_of_pos hq] at hx
  have hy := abs_sub (a⁻¹.re*x.re - a⁻¹.im*x.im) (-(a⁻¹.im*x.im))
  rw [sub_neg_eq_add,sub_add_cancel,← mul_re,hh,abs_neg,abs_mul,abs_mul,abs_of_pos hq] at hy
  have hi : |v.im| ≤ a⁻¹.re * |x.im| + a⁻¹.re * |x.re| :=
    hx.trans (by gcongr; exact b.height)
  have hc : a⁻¹.re*|x.re| ≤ 2*a⁻¹.re + 2*ρ*(a⁻¹.re*|x.im|+a⁻¹.re*|x.re|) +
      (ρ*a⁻¹.re)*|x.im| := by
    exact hy.trans (add_le_add (he.trans (by gcongr)) (by gcongr))
  apply le_of_mul_le_mul_left _ hq
  have hf := mul_le_mul_of_nonneg_right hr (mul_nonneg hq.le (abs_nonneg x.re))
  change a⁻¹.re * |x.re| ≤ a⁻¹.re * (3+4*ρ*|x.im|)
  linarith [mul_nonneg hp (mul_nonneg hq.le (abs_nonneg x.im))]

end LeanLibrary.PassageCrossing
