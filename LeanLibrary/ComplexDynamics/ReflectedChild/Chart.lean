module

public import LeanLibrary.ComplexDynamics.ReflectedChild.Clock
public import LeanLibrary.ComplexDynamics.ExteriorCylinder.Result

/-! ReflectedChild — Chart. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReflectedChild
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

theorem continuation {T : Set ℂ}
    (c : MarkedCut.Clear h a B U) (p : CriticalInverse.Principal h S₀ G)
    (q : Full h (PetalExtension.source S₀ a) a s U B l E) (g : Rotated s b (projection s E) φ)
    (hm : 0 < m) (hy : AnalyticOnNhd ℂ Y (band P)) (hmk : Y 1 = criticalValue)
    (hi : InjOn Y (band P))
    (L : Lift s (band P) Y Z)
    (he : ∀ w ∈ band (P-1), transition s b φ (Z w) (Z (w+1)) ∧
      elapsed s b l E φ (Z w) (Z (w+1)) = m)
    (ha : IsPreconnected A) (hs : A ⊆ band P) (h1 : (1:ℂ) ∈ A)
    (hh : ∀ z ∈ A, clean Y z)
    (ht : IsPreconnected T) (htl : T ⊆ A) (htr : ∀ z ∈ T, z+1 ∈ A)
    (hx : x ∈ T) (hx' : s.re * (Y (x+1)).im < 0) :
    CriticalChartStep.chart a s G U Y 1 = criticalValue ∧
    AnalyticOnNhd ℂ (CriticalChartStep.chart a s G U Y) A ∧ InjOn (CriticalChartStep.chart a s G U Y) A ∧
    EqOn Z (logarithm s Y) A ∧
    ∀ z ∈ T, Travel (twist h (turn a)) (PetalExtension.source S₀ a) m
      (CriticalChartStep.chart a s G U Y z) (CriticalChartStep.chart a s G U Y (z+1)) := by
  have K := principal_lift q.sign (hy.mono hs) hh hmk
  have hZ := ChildLift.unique (show Lift s A Y Z from
    ⟨L.sign,L.cont.mono hs,fun _ hz => L.projects _ (hs hz),L.mark⟩) K ha h1
  refine ⟨chart_mark c hmk,fun z hz => chart_analytic q.sign c p (hy _ (hs hz))
    (hh z hz),chart_inj c p K (hi.mono hs),hZ,?_⟩
  have hz : AnalyticOnNhd ℂ (logarithm s Y) A :=
    fun _ h => principal_analytic (hy _ (hs h)) (hh _ h)
  intro w hw
  refine propagate (Z := logarithm s Y) (T := fun z => logarithm s Y (z+1)) c p q g
    hm ht (hz.mono htl) (fun z h => (hz _ (htr z h)).comp (f := fun z => z+1)
      (analyticAt_id.add analyticAt_const)) (fun _ _ => narrow_log q.sign _ _)
      (fun _ _ => narrow_log q.sign _ _) ?_ hx (positive_log q.sign hx') hw
  intro z h
  have hu := (hs (htr z h)).2
  rw [add_re,one_re] at hu
  rw [← hZ (htl h),← hZ (htr z h)]
  exact he _ ⟨(hs (htl h)).1,by linarith⟩

theorem mirror_analytic (ha : AnalyticOnNhd ℂ Y (band P)) :
    AnalyticOnNhd ℂ (mirror Y) (band P) := by
  intro z hz
  have he := (ha _ (conj_band hz)).star_star
  change AnalyticAt ℂ (mirror Y) (conj (conj z)) at he
  rwa [starRingEnd_self_apply] at he

theorem mirror_inj (hi : InjOn Y (band P)) : InjOn (mirror Y) (band P) := by
  intro x hx y hy he
  exact (starRingEnd ℂ).injective (hi (conj_band hx) (conj_band hy) ((starRingEnd ℂ).injective he))

theorem flipped_mark (hm : Y 1 = criticalValue) : mirror Y 1 = criticalValue := by
  norm_num [mirror,hm,criticalValue,map_ofNat]

theorem conj_box (hz : z ∈ CriticalChartBox.box R H) : conj z ∈ CriticalChartBox.box R H := by
  simpa only [CriticalChartBox.box,mem_ofPred_eq,conj_re,conj_im,abs_neg] using hz

theorem flipped_clean (hz : clean Y (conj z)) : clean (mirror Y) z := by
  have hh : mirror Y z / criticalValue = conj (Y (conj z) / criticalValue) := by
    norm_num [mirror,criticalValue,map_ofNat]
  rw [clean,hh,mem_slitPlane_iff,conj_re,conj_im,neg_ne_zero]
  exact mem_slitPlane_iff.mp hz

theorem flipped_anchor (hs : Sign s)
    (hz : (-s).re * (Y (CriticalChartBox.witness (-s)+1)).im < 0) :
    s.re * (mirror Y (CriticalChartBox.witness s + 1)).im < 0 := by
  have he : conj (CriticalChartBox.witness s+1) = CriticalChartBox.witness (-s)+1 := by
    rcases hs with rfl|rfl <;> norm_num [CriticalChartBox.witness,map_ofNat]
    ring
  rw [mirror,conj_im,he,mul_neg,← neg_mul,← neg_re]
  exact hz

end LeanLibrary.ReflectedChild
