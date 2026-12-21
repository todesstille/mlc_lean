module

public import LeanLibrary.ComplexDynamics.TransitArcs.Interval

/-! TransitArcs — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitArcs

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
open LeanLibrary.PhaseTargets
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

/-- The order along the simple phase arc is the superattracting
parameter, the critical landing at the fixed point, then an exterior
point. This statement does not identify a particular wake. -/
structure Arc (N : ℕ) (B : ℝ) (γ : ℝ → ℂ) : Prop where
  continuous : ContinuousOn γ interval
  injective : InjOn γ interval
  bounded : ∀ x ∈ interval, ‖γ x‖ ≤ B
  equation : ∀ x ∈ interval, turn (angle N (γ x)) * orbit Qzero (angle N (γ x)) N =
    -((x:ℂ)^2)
  period : minimalPeriod (quadraticMap (param (angle N (γ centerMark)))) 0 = N+1
  tip : Landing (angle N (γ tipMark)) N
  exterior : param (angle N (γ 2)) ∉ mandelbrotSet

theorem transit_arcs :
    ∃ B > 0, ∀ᶠ N : ℕ in atTop, ∃ γ, Arc N B γ := by
  have hc : IsCompact interval := isCompact_Icc
  obtain ⟨B,hB,h⟩ := untwisted_target (hc.image axis_cont)
    (image_subset_iff.mpr (fun _ hx => axis_mem hx))
  have hl : ∀ᶠ a : ℂ in 𝓝 0, 1/2 < ‖turn a‖ :=
    turn_jet.2.2.continuousAt.norm.eventually (lt_mem_nhds (by norm_num [turn_jet.2.1]))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp hl
  refine ⟨B,hB,?_⟩
  filter_upwards [h,exact_period B,angle_small B hr] with N hn hp ha
  obtain ⟨g,hg,_,hg',he⟩ := hn
  have hm : MapsTo axis interval (axis '' interval) := mapsTo_image _ _
  have hb (x) (hx : x ∈ interval) := (he _ (hm hx)).1
  have hu (x) (hx : x ∈ interval) := (he _ (hm hx)).2.1
  have hc' := marked
  have h₂ : (2:ℝ) ∈ interval := by norm_num [interval]
  refine ⟨g ∘ axis,hg.comp axis_cont.continuousOn hm,?_,hb,
    fun x hx => (hu _ hx).trans (axis_square x),?_,?_,?_⟩
  · intro x hx y hy he'
    exact ofReal_injective (mul_right_cancel₀ I_ne_zero (hg' (hm hx) (hm hy) he'))
  · exact hp _ (hb _ hc'.1) ((hu _ hc'.1).trans marks_sq.1)
  · exact landing ((hu _ hc'.2.1).trans marks_sq.2.1)
  · exact outside (hr' (ha _ (mem_closedBall_zero_iff.mpr (hb _ h₂))).1).le
      ((hu _ h₂).trans marks_sq.2.2)

end LeanLibrary.TransitArcs
