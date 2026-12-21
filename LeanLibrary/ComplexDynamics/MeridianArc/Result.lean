module

public import LeanLibrary.ComplexDynamics.MeridianArc.Cross

/-! MeridianArc — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MeridianArc

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain


open LeanLibrary.CriticalShot LeanLibrary.MovingPhase LeanLibrary.LiftedFamily
open LeanLibrary.HyperbolicComponents LeanLibrary.Tuning
open LeanLibrary.TrappedReturn LeanLibrary.ExteriorLogarithm LeanLibrary.CardioidPortrait
open LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge LeanLibrary.SheetEscape
open LeanLibrary.QuadraticShot LeanLibrary.PhaseWindow
open LeanLibrary.CuspMirror LeanLibrary.OuterBridge LeanLibrary.PhaseTargets LeanLibrary.TransitArcs
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

/-- The two marked centers are different and complex conjugate.
Their common bridge crosses the exterior real parameter ray.
The uniform cubic scale controls every pair on the bridge. -/
theorem meridian_bridge :
    ∃ B > 0, ∀ᶠ N : ℕ in atTop, ∃ P,
      let H := OuterBridge.plane N ∘ P
      Bridge N B P ∧ InjOn H targets ∧ ContinuousOn H targets ∧
        H (OuterBridge.lower centerMark) = conj (H (axis centerMark)) ∧
        (H (axis centerMark)).im ≠ 0 ∧
        (∃ x ∈ targets, (H x).im = 0 ∧ 1/4 < (H x).re ∧ H x ∉ mandelbrotSet) ∧
        (∀ x ∈ targets, ∀ y ∈ targets,
          3 * dist (P x) (P y) ≤ (N:ℝ)^3 * dist (H x) (H y) ∧
          (N:ℝ)^3 * dist (H x) (H y) ≤ 42 * dist (P x) (P y)) := by
  obtain ⟨B,hB,h⟩ := conjugate_bridge
  refine ⟨B,hB,?_⟩
  filter_upwards [h,scale B,angle_small B (by norm_num : (0:ℝ) < 1/10),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop B)] with N hn hs ha hN
  obtain ⟨P,hp,hj,hc,he⟩ := hn
  obtain ⟨x,hx,hr⟩ := crosses hc he
  have ht := TransitArcs.marked.1
  have hu : axis centerMark ∈ targets := Or.inl (Or.inl (mem_image_of_mem axis ht))
  have hv : OuterBridge.lower centerMark ∈ targets :=
    Or.inl (Or.inr (mem_image_of_mem OuterBridge.lower ht))
  have hb := hp.bounded x hx
  have hl := meridian (OuterBridge.upper hN hb
    (mem_ball_zero_iff.mp (ha _ (mem_closedBall_zero_iff.mpr hb)).1)).1 hr
  refine ⟨P,hp,hj,hc,he,?_,⟨x,hx,hr,hl,real_escape hl hr⟩,
    fun u hu v hv => hs _ _ (hp.bounded u hu) (hp.bounded v hv)⟩
  intro hi
  rw [comp_apply] at hi
  have hd := hj hv hu (he.trans (Complex.ext (conj_re _)
    ((conj_im _).trans (by rw [hi,neg_zero];exact hi.symm))))
  have hh : axis centerMark ≠ 0 := (axis_mem ht).1
  change -axis centerMark = axis centerMark at hd
  exact hh (by linear_combination -hd / 2)

end LeanLibrary.MeridianArc
