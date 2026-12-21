module

public import LeanLibrary.ComplexDynamics.CriticalChartStep.Log

/-! CriticalChartStep — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalChartStep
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

def chart (a s : ℂ) (G U Y : ℂ → ℂ) : ℂ → ℂ :=
  criticalLift a G U ∘ logarithm s Y

theorem chart_mark (c : MarkedCut.Clear h a B U) (hy : Y 1 = criticalValue) :
    chart a s G U Y 1 = criticalValue := by rw [chart,comp_apply,normalize s hy,point_mark c]

theorem chart_analytic (hs : Sign s) (c : MarkedCut.Clear h a B U)
    (p : CriticalInverse.Principal h S₀ G) (hy : AnalyticAt ℂ Y z) (hc : clean Y z) :
    AnalyticAt ℂ (chart a s G U Y) z :=
  (point_analytic c p (narrow_log hs Y z)).comp (principal_analytic hy hc)

theorem chart_inj (c : MarkedCut.Clear h a B U) (p : CriticalInverse.Principal h S₀ G)
    (L : Lift s A Y (logarithm s Y)) (hi : InjOn Y A) : InjOn (chart a s G U Y) A := by
  intro x hx y hy he
  exact lift_inj L hi hx hy (point_inj c p (narrow_log L.sign Y x) (narrow_log L.sign Y y) he)

/-- A single analytic branch with critical normalization, without an
integer translation depending on the point. Both sets may contain edges. -/
theorem continuation {T : Set ℂ}
    (c : MarkedCut.Clear h a B U) (p : CriticalInverse.Principal h S₀ G)
    (q : Full h (PetalExtension.source S₀ a) a s U B l E) (g : Rotated s b (projection s E) φ)
    (hm : 0 < m) (u : NormalizedTransit.Normalized (restriction φ) v P Y)
    (L : Lift s (band P) Y Z)
    (he : ∀ w ∈ band (P-1), transition s b φ (Z w) (Z (w+1)) ∧
      elapsed s b l E φ (Z w) (Z (w+1)) = m)
    (ha : IsPreconnected A) (hs : A ⊆ band P) (h1 : (1:ℂ) ∈ A)
    (hh : ∀ z ∈ A, clean Y z)
    (ht : IsPreconnected T) (htl : T ⊆ A) (htr : ∀ z ∈ T, z+1 ∈ A)
    (hx : x ∈ T) (hx' : s.re * (Y (x+1)).im < 0) :
    chart a s G U Y 1 = criticalValue ∧
    AnalyticOnNhd ℂ (chart a s G U Y) A ∧ InjOn (chart a s G U Y) A ∧
    EqOn Z (logarithm s Y) A ∧
    ∀ z ∈ T, Travel (twist h (turn a)) (PetalExtension.source S₀ a) m
      (chart a s G U Y z) (chart a s G U Y (z+1)) := by
  have K := principal_lift q.sign (u.analytic.mono hs) hh u.mark
  have hZ := ChildLift.unique (show Lift s A Y Z from
    ⟨L.sign,L.cont.mono hs,fun _ hz => L.projects _ (hs hz),L.mark⟩) K ha h1
  refine ⟨chart_mark c u.mark,fun z hz => chart_analytic q.sign c p (u.analytic _ (hs hz))
    (hh z hz),chart_inj c p K (u.univalent.mono hs),hZ,?_⟩
  have hz : AnalyticOnNhd ℂ (logarithm s Y) A :=
    fun _ h => principal_analytic (u.analytic _ (hs h)) (hh _ h)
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

end LeanLibrary.CriticalChartStep
