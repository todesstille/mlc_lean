module

public import LeanLibrary.ComplexDynamics.OuterBridge.Rim

/-! OuterBridge — Arms. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OuterBridge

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
open LeanLibrary.PhaseTargets LeanLibrary.TransitArcs
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

theorem radius_escape (ha : 1/2 ≤ ‖turn a‖)
    (he : turn a * orbit Qzero a N = u^2) (hu : ‖u‖ = 2) :
    param a ∉ mandelbrotSet := by
  intro hm
  have hh := radius_two hm ((filled_iter_iff _ _ (N+1)).mpr (mem_mandelbrotSet_iff.mp hm))
  rw [affine_hit he,norm_mul] at hh
  have hl := norm_le_norm_sub_add (27/16*u^2) (-(1/2:ℂ))
  rw [sub_neg_eq_add,norm_mul,norm_div,norm_ofNat,norm_ofNat,norm_pow,hu,norm_neg,
    norm_div,norm_one,norm_ofNat] at hl
  nlinarith

structure Bridge (N : ℕ) (B : ℝ) (P : ℂ → ℂ) : Prop where
  continuous : ContinuousOn P targets
  injective : InjOn P targets
  bounded : ∀ u ∈ targets, ‖P u‖ ≤ B
  equation : ∀ u ∈ targets, turn (angle N (P u)) * orbit Qzero (angle N (P u)) N = u^2
  upper : Arc N B (P ∘ axis)
  lower_arm : Arc N B (P ∘ lower)
  escapes : ∀ x ∈ rangeR, param (angle N (P (rim x))) ∉ mandelbrotSet

theorem make_arc
    (hc : ContinuousOn P targets) (hj : InjOn P targets)
    (hb : ∀ u ∈ targets, ‖P u‖ ≤ B)
    (he : ∀ u ∈ targets, turn (angle N (P u)) * orbit Qzero (angle N (P u)) N = u^2)
    (hp : ∀ t : ℂ, ‖t‖ ≤ B → turn (angle N t) * orbit Qzero (angle N t) N = -8/27 →
      minimalPeriod (quadraticMap (param (angle N t))) 0 = N+1)
    (hl : ∀ u ∈ targets, 1/2 ≤ ‖turn (angle N (P u))‖)
    {A : ℝ → ℂ} (ha : Continuous A) (hi : Injective A) (hm : MapsTo A interval targets)
    (hs : ∀ x, A x ^ 2 = axis x ^ 2) : Arc N B (P ∘ A) := by
  have hh (x) (hx : x ∈ interval) := (he _ (hm hx)).trans (hs _)
  have ht := TransitArcs.marked
  have h₂ : (2:ℝ) ∈ interval := by norm_num [interval]
  exact ⟨hc.comp ha.continuousOn hm, hj.comp hi.injOn hm,fun _ hx => hb _ (hm hx),
    fun _ hx => (hh _ hx).trans (axis_square _),
    hp _ (hb _ (hm ht.1)) ((hh _ ht.1).trans marks_sq.1),
    landing ((hh _ ht.2.1).trans marks_sq.2.1),
    radius_escape (hl _ (hm h₂)) (he _ (hm h₂)) (by
      have hh' := congrArg norm (hs 2)
      rw [marks_sq.2.2,norm_pow,norm_neg,norm_ofNat] at hh'
      nlinarith [norm_nonneg (A 2)])⟩

end LeanLibrary.OuterBridge
