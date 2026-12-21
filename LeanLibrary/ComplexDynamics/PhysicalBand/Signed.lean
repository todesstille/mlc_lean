module

public import LeanLibrary.ComplexDynamics.PhysicalBand.Restore

/-! PhysicalBand — Signed. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalBand
open LeanLibrary.LogarithmicCover LeanLibrary.SignedCriticalChart
open LeanLibrary.BandContinuation
open LeanLibrary.CriticalUnion
open LeanLibrary.ConicalChart
open LeanLibrary.LocalShift
open LeanLibrary.ConicalTravel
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

variable {j' k' : ℤ} {p q r' : ℕ}
theorem signed {A : ℝ} (e : Precise ε d l μ C δ L O T)
    (b : Selection A (ConicalTravel.threshold d) R ε) (hw : R ≤ μ)
    (hdc : UniformChildSlope.Bound T C δ A (1/256))
    (hb : CriticalInverse.Based h V)
    (ha : a ∈ ball (0:ℂ) δ) (ht : sector a) (hs : Sign s)
    (hv : v ∈ ball (0:ℂ) δ) (hv' : sector v) (hi : Sign i) (hvt : TiltedAngle v)
    (hd : -angle h a s = v-k) (hu : oriented a s k) (hk : k ≠ 0)
    : ∃ F, Realized h V a s k.natAbs (|a⁻¹.re|-C+1) (|v⁻¹.re|-C+1) R
      (surface T h V a s) (childPoint O T h V a s v i) F := by
  by_cases hp : 0 < a.re
  · have hh : 0 ≤ a⁻¹.re := by rw [inv_re];exact div_nonneg hp.le (normSq_nonneg _)
    rw [oriented,ite_eq_left hp] at hu
    have hr : |a.im| ≤ a.re := by simpa [abs_of_pos hp] using ht.2
    simpa only [abs_of_nonneg hh,surface,childPoint,SignedFamily.base,coordinate,ite_eq_left hp]
      using PhysicalBand.right e b hw hdc hb ha ht.1 hr hs hv hv' hi hvt hd hu hk
  have ha' : angleMirror a ∈ ball (0:ℂ) δ := by simpa [angleMirror] using ha
  have hn : angleMirror a ≠ 0 := by simp [angleMirror,ht.1]
  have hr : |(angleMirror a).im| ≤ (angleMirror a).re := by
    simpa [angleMirror,abs_of_nonpos (not_lt.mp hp)] using ht.2
  have hi' := flip_input (e.base (mirror_based hb) ha' hn hr hs).1
  have hd' : -angle (mirror h) (angleMirror a) s = angleMirror v - ((-k:ℤ):ℂ) := by
    rw [mirror_angle hb.base hi'.window_mem,angleMirror,angleMirror,Int.cast_neg]
    have hc := congrArg (starRingEnd ℂ) hd
    rw [map_neg,map_sub,map_intCast] at hc
    linear_combination -hc
  rw [oriented,ite_eq_right hp] at hu
  have hu' : s * ((-k:ℤ):ℂ) = ((-k).natAbs:ℂ) := by
    rw [Int.cast_neg,mul_neg,hu,neg_neg,Int.natAbs_neg]
  have hvt' : TiltedAngle (angleMirror v) := by simpa [TiltedAngle,angleMirror,neg_div] using hvt
  obtain ⟨F,hF⟩ := PhysicalBand.right e b hw hdc (mirror_based hb) ha' hn hr hs
    (by simpa [angleMirror] using hv) (by simpa [LiftSeam.sector,angleMirror] using hv') hi
    hvt' hd' hu' (neg_ne_zero.mpr hk)
  have hh : a⁻¹.re ≤ 0 := by rw [inv_re];exact div_nonpos_of_nonpos_of_nonneg (not_lt.mp hp) (normSq_nonneg _)
  rw [Int.natAbs_neg,mirror_reciprocal,mirror_reciprocal,abs_neg] at hF
  rw [abs_of_nonpos hh,reverse_child hp hv']
  refine ⟨mirror F,?_⟩
  rw [surface,ite_eq_right hp]
  exact PhysicalBand.restore hp hF (SectorAtlas.positive hn hr)

end LeanLibrary.PhysicalBand
