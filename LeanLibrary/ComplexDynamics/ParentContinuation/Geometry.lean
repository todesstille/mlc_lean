module

public import LeanLibrary.ComplexDynamics.LowerHornLimit.Result
public import TauCeti.Analysis.Complex.Conformal.Vitali

/-! Analytic continuation of a moving parent on the whole union by Vitali. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ParentContinuation
open LeanLibrary.CriticalUnion
open LeanLibrary.OutgoingPassage
open LeanLibrary.OutgoingRigidity LeanLibrary.OutletSelectionLimit LeanLibrary.AnalyticMotion
open LeanLibrary.OutgoingTrace LeanLibrary.UpperHornAnchor
open LeanLibrary.TransportWinding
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

variable {E₀ : ℂ → ℂ}

variable {C δ μ : ℝ} {a₀ : ℕ → ℂ} {M : ℕ → ℝ} {F X G₀ : ℕ → ℂ → ℂ} {Ω : ℕ → Set ℂ}
variable {A₀ : ℕ → Set ℂ} {c : ℂ}
variable {Y₀ : ℕ → ℂ → ℂ}

def axisAt (z : ℂ) := (z.im:ℂ)*I

theorem axis_re (z : ℂ) : (axisAt z).re = 0 := by simp [axisAt]

theorem axis_width (z : ℂ) : ‖z-axisAt z‖ = |z.re| := by
  rw [show z-axisAt z = (z.re:ℂ) by unfold axisAt;linear_combination -(Complex.re_add_im z),
    norm_real,Real.norm_eq_abs]

theorem horizontal (hz : z ∈ CriticalUnion.cover H) :
    segment ℝ (axisAt z) z ⊆ CriticalUnion.cover H := by
  rw [segment_eq_image]
  rintro _ ⟨b,hb,rfl⟩
  have he : |((1-b) • axisAt z + b • z).re| ≤ |z.re| := by
    rw [add_re,smul_re,smul_re,axis_re,smul_zero,zero_add,smul_eq_mul,abs_mul,abs_of_nonneg hb.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hb.2
  rcases hz with h|h
  · exact Or.inl (he.trans_lt h)
  have hi : ((1-b) • axisAt z + b • z).im = z.im := by
    simp only [axisAt,add_im,smul_im,mul_im,I_re,I_im,ofReal_im,ofReal_re,smul_eq_mul]
    ring
  right
  change H+32*(|z.re|+7) < |z.im| at h
  unfold CriticalUnion.high
  simp only [mem_ofPred_eq,hi]
  linarith

theorem middle_convex : Convex ℝ CriticalUnion.middle := by
  have he : CriticalUnion.middle = {z : ℂ | -1 < z.re} ∩ {z : ℂ | z.re < 1} := by
    ext z
    exact (abs_lt (a := z.re) (b := (1:ℝ)))
  rw [he]
  exact (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)

theorem connected (H : ℝ) : IsPreconnected (CriticalUnion.cover H) := by
  apply isPreconnected_of_forall (0:ℂ)
  intro z hz
  have ha : axisAt z ∈ CriticalUnion.middle := by simp [CriticalUnion.middle,narrow,axis_re]
  exact ⟨CriticalUnion.middle ∪ segment ℝ (axisAt z) z,union_subset subset_union_left (horizontal hz),
    Or.inl (by simp [CriticalUnion.middle,narrow]),Or.inr (right_mem_segment ℝ _ _),
    IsPreconnected.union _ ha (left_mem_segment ℝ _ _) middle_convex.isPreconnected
      (convex_segment _ _).isPreconnected⟩

def sourceSide : Set ℂ := {z | 0 ≤ z.re ∧ z.re < 1}

theorem source_mid (hz : z ∈ sourceSide) : z ∈ CriticalUnion.middle :=
  by change |z.re| < 1;rw [abs_of_nonneg hz.1];exact hz.2

structure Patch (f U : ℂ → ℂ) (H : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ f (CriticalUnion.cover H)
  injective : InjOn f CriticalUnion.middle
  agrees : ∀ z ∈ sourceSide, f z = U (z+1)
  edge : ∀ z ∈ sourceSide, ‖f z‖ ≤ 1
  small : ∀ z ∈ CriticalUnion.high H, ‖f z‖ ≤ 1

end LeanLibrary.ParentContinuation
