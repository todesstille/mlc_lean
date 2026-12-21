module

public import LeanLibrary.ComplexDynamics.PassageLog.Glue

/-! PassageLog — Drift. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PassageLog
open LeanLibrary.PassageCrossing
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

theorem scale_bound (hx : x ∈ cutRegion) (hσ : ‖s‖ ≤ 1) (hs : s ≠ 0) :
    2*Real.pi*x.im ≤ 2+|Real.log ‖s / den x‖| := by
  have hd : den x ≠ 0 := by rw [← branch_exp hx]; exact Complex.exp_ne_zero _
  let y := s / den x
  have hy : 0 < ‖y‖ := norm_pos_iff.mpr (div_ne_zero hs hd)
  have he : Complex.exp (-kappa*x) * y = y - s := by
    have hh : den x * y = s := mul_div_cancel₀ _ hd
    rw [den] at hh
    linear_combination -hh
  have hu := norm_sub_le y s
  rw [← he,norm_mul,Complex.norm_exp] at hu
  have hr : (-kappa*x).re = 2*Real.pi*x.im := by simp [kappa,mul_re,mul_im]
  rw [hr] at hu
  have ht := Real.one_le_exp_iff.mpr (abs_nonneg (Real.log ‖y‖))
  have hl := Real.exp_le_exp.mpr (le_abs_self (Real.log ‖y‖))
  rw [Real.exp_log hy] at hl
  have hv := Real.add_one_le_exp (2:ℝ)
  have hb : Real.exp (2*Real.pi*x.im + Real.log ‖y‖) ≤
      Real.exp (2 + |Real.log ‖y‖|) := by
    rw [Real.exp_add,Real.exp_add,Real.exp_log hy]
    by_cases h : 1 ≤ ‖y‖
    · nlinarith
    · nlinarith
  by_cases h : 1 ≤ ‖y‖
  · have hn := Real.log_nonneg h
    change _ ≤ 2+|Real.log ‖y‖|
    linarith [Real.exp_le_exp.mp hb,abs_nonneg (Real.log ‖y‖)]
  have hh : Real.exp (2*Real.pi*x.im + Real.log ‖y‖) ≤ Real.exp 2 := by
    rw [Real.exp_add,Real.exp_log hy]
    linarith
  change _ ≤ 2+|Real.log ‖y‖|
  linarith [Real.exp_le_exp.mp hh,neg_le_abs (Real.log ‖y‖)]

theorem drift (hx : x ∈ cutRegion) (hσ : ‖s‖ ≤ 1) (hs : s ≠ 0)
    (hp : 0 ≤ ρ) (hr : |x.re| ≤ 3+4*ρ*|x.im|) :
    |(branch x).im| ≤ 8*Real.pi + 4*ρ*(2+|Real.log ‖s / den x‖|) := by
  have ha := mul_nonneg hp (abs_nonneg (Real.log ‖s / den x‖))
  unfold branch
  split_ifs with h
  · rw [upperLog,add_im,phase_im,Complex.log_im]
    rw [abs_of_nonneg h] at hr
    have hb := mul_le_mul_of_nonneg_left (scale_bound hx hσ hs) hp
    have ht := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl (upper_pos hx h)))
    rw [abs_le]
    constructor <;> linarith [Real.pi_pos,mul_le_mul_of_nonneg_left (abs_le.mp hr).1 Real.pi_pos.le,
      mul_le_mul_of_nonneg_left (abs_le.mp hr).2 Real.pi_pos.le]
  · rw [lowerLog,Complex.log_im]
    have ht := abs_arg_lt_pi_div_two_iff.mpr (.inl (lower_pos hx (not_le.mp h).le))
    linarith [Real.pi_pos]

end LeanLibrary.PassageLog
