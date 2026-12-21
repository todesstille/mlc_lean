module

public import LeanLibrary.ComplexDynamics.SignedCriticalChart.Both

/-! SignedCriticalChart — Digit. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedCriticalChart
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

theorem orientation (hs : Sign s) (hm : DigitChart.Large r (k:ℂ))
    (hr : ‖a⁻¹-s*k‖ ≤ 2*DigitChart.errDigit r) : oriented a s k := by
  have he := (abs_re_le_norm _).trans hr
  rw [sub_re] at he
  have ht : |(s*k).re| = ‖(k:ℂ)‖ := by rcases hs with rfl|rfl <;> simp
  have hu : (s*(k:ℂ)).im = 0 := by rcases hs with rfl|rfl <;> simp
  have hn := hm.margin
  have hb : ((k.natAbs:ℂ)).re = ‖(k:ℂ)‖ := by
    rw [natCast_re,Complex.norm_intCast]
    rcases le_total 0 k with h|h
    · rw [abs_of_nonneg (by exact_mod_cast h : (0:ℝ) ≤ k),← Int.cast_natCast,Int.natAbs_of_nonneg h]
    rw [abs_of_nonpos (by exact_mod_cast h : (k:ℝ) ≤ 0),← Int.cast_natCast,← Int.natAbs_neg k,Int.natAbs_of_nonneg (neg_nonneg.mpr h),Int.cast_neg]
  have hi := hm.big
  unfold oriented
  split_ifs with hp
  · have hh : 0 ≤ a⁻¹.re := by rw [inv_re];exact div_nonneg hp.le (normSq_nonneg _)
    have hpos : 0 < (s*k).re := by
      by_contra! h
      rw [abs_of_nonpos h] at ht
      linarith [(abs_le.mp he).2]
    rw [abs_of_pos hpos] at ht
    exact Complex.ext (ht.trans hb.symm) (by rw [hu,natCast_im])
  have hh : a⁻¹.re ≤ 0 := by rw [inv_re];exact div_nonpos_of_nonpos_of_nonneg (not_lt.mp hp) (normSq_nonneg _)
  have hneg : (s*k).re < 0 := by
    by_contra! h
    rw [abs_of_nonneg h] at ht
    linarith [(abs_le.mp he).1]
  rw [abs_of_neg hneg] at ht
  exact Complex.ext (by rw [neg_re,hb];linarith) (by rw [hu,neg_im,natCast_im,neg_zero])

theorem digit {F : ℂ → ℂ → ℂ} {Ω : ℂ → Set ℂ}
    (e : Precise ε d l μ C δ L O T) (hb : DigitReturn.DiskFamily F Ω r)
    (hr : SmallAngles r) (hd : r ≤ δ) (hs : Sign s) (hk : DigitChart.Large r (k:ℂ))
    (hv : v ∈ ball (0:ℂ) r) (hv' : sector v) (hi : Sign i)
    (hR : 2 ≤ R) (hH : 3 ≤ H) (hw : R ≤ μ+1) (he : ε ≤ allowance)
    (he' : ε*(27+18*(R-1+H)) ≤ 3) :
    let a := DigitReturn.parameter F r s k v
    ∃ Z, Link (F a) (Ω a) a s k.natAbs R H (|a⁻¹.re|-C+1)
      (surface T (F a) (Ω a) a s) (childPoint O T (F a) (Ω a) a s v i) Z := by
  have h₀ := DigitReturn.change hr hb.holomorphic hs hk
  have h₁ := ball_subset_ball (half_le_self hr.pos.le) (h₀.maps hv)
  have h₂ : k ≠ 0 := by
    intro h
    have hh := hk.big
    norm_num [h] at hh
  exact signed e (hb.based _ h₁) (ball_subset_ball hd h₁) (h₀.sectorial _ hv) hs
    (ball_subset_ball hd hv) hv' hi (h₀.output _ hv) (orientation hs hk (h₀.reciprocal _ hv))
    h₂ hR hH hw he he'

end LeanLibrary.SignedCriticalChart
