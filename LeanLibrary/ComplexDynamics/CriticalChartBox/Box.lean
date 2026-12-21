module

public import LeanLibrary.ComplexDynamics.CriticalChartBox.Anchor

/-! CriticalChartBox — Box. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalChartBox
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

def box (R H : ℝ) : Set ℂ := {z | 1 ≤ z.re ∧ z.re ≤ R ∧ |z.im| ≤ H}
def witness (s : ℂ) := 1 - s * 3 * Complex.I

theorem convex_box (R H : ℝ) : Convex ℝ (box R H) := by
  have he : box R H = {z : ℂ | 1 ≤ z.re} ∩ ({z : ℂ | z.re ≤ R} ∩
      ({z : ℂ | -H ≤ z.im} ∩ {z : ℂ | z.im ≤ H})) := by ext;simp [box,abs_le]
  rw [he]
  exact (convex_halfSpace_re_ge _).inter ((convex_halfSpace_re_le _).inter
    ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _)))

theorem mark_in (hr : 2 ≤ R) (hh : 3 ≤ H) : (1:ℂ) ∈ box R H := by
  simp [box]
  constructor <;> linarith

theorem before (hw : w ∈ box (R-1) H) : w ∈ box R H :=
  ⟨hw.1,by linarith [hw.2.1],hw.2.2⟩

theorem after (hw : w ∈ box (R-1) H) : w+1 ∈ box R H := by
  simp only [box,mem_ofPred_eq,add_re,one_re,add_im,one_im,add_zero]
  exact ⟨by linarith [hw.1],by linarith [hw.2.1],hw.2.2⟩

theorem box_band (hr : R ≤ P) : box R H ⊆ band P :=
  fun _ h => ⟨h.1,h.2.1.trans hr⟩

theorem box_witness (hs : Sign s) (hr : 2 ≤ R) (hh : 3 ≤ H) :
    witness s ∈ box (R-1) H ∧ (witness s + 1).re = 2 ∧ (witness s + 1).im = -s.re*3 := by
  rcases hs with rfl|rfl <;> norm_num [witness,box] <;> constructor <;> linarith

theorem size (hw : w ∈ box R H) : ‖w-1‖ ≤ R-1+H := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [sub_re,one_re,sub_im,one_im,sub_zero,abs_of_nonneg (sub_nonneg.mpr hw.1)]
  exact add_le_add (by linarith [hw.2.1]) hw.2.2

structure Approx (f Y : ℂ → ℂ) (R H : ℝ) : Prop where
  width : 2 ≤ R
  height : 3 ≤ H
  model : ∃ g j ε, Tilted f g ∧ Inverse g j ∧ ε ≤ NormalizedTransit.allowance ∧
    ε*(27+18*(R-1+H)) ≤ 3 ∧ ∀ z ∈ box R H, ‖Y z - MarkedStrip.physical j z‖ ≤ ε

theorem Approx.tests (d : Approx f Y R H) (hs : Sign s) :
    (∀ z ∈ box R H, clean Y z) ∧ s.re * (Y (witness s+1)).im < 0 := by
  obtain ⟨g,j,ε,hg,hj,he,hb,hc⟩ := d.model
  obtain ⟨hw,hw',hw''⟩ := box_witness hs d.width d.height
  refine ⟨?_,signed_anchor hs hg hj hw' hw'' ((hc _ (after hw)).trans he)⟩
  intro z hz
  have hε := (norm_nonneg _).trans (hc _ hz)
  exact close_clean hg hj hz.1 (hc _ hz)
    ((mul_le_mul_of_nonneg_left (by linarith [size hz]) hε).trans hb)

end LeanLibrary.CriticalChartBox
