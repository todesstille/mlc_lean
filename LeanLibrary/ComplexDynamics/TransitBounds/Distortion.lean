module

public import LeanLibrary.ComplexDynamics.TransitBounds.Normal

/-! TransitBounds — Distortion. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitBounds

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
open LeanLibrary.MeridianArc LeanLibrary.CuspMirror LeanLibrary.OuterBridge LeanLibrary.PhaseTargets LeanLibrary.TransitArcs
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

theorem distortion (B : ℝ) :
    ∃ C > 0, ∀ᶠ N : ℕ in atTop,
      (∀ x ∈ closedBall (0:ℂ) B, ‖deriv (picture N) x‖ ≤ C) ∧
      ∀ x ∈ closedBall (0:ℂ) B, ∀ y ∈ closedBall (0:ℂ) B,
        dist (picture N x) (picture N y) ≤ C*dist x y := by
  obtain ⟨C,hC,h⟩ := normal (B+1)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with N hn
  have ha : AnalyticOnNhd ℂ (picture N) (closedBall 0 (B+1)) := fun _ hz => (hn _ hz).1
  have hu (x) (hx : x ∈ closedBall (0:ℂ) B) : ‖deriv (picture N) x‖ ≤ C := by
    have hs : closedBall x 1 ⊆ closedBall (0:ℂ) (B+1) := by
      intro z hz
      exact mem_closedBall.mpr (by linarith [mem_closedBall.mp hx,mem_closedBall.mp hz,dist_triangle z x (0:ℂ)])
    simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
      (ha.differentiableOn.diffContOnCl_ball hs)
      (fun z hz => (hn z (hs (sphere_subset_closedBall hz))).2)
  refine ⟨hu,?_⟩
  intro x hx y hy
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_closedBall 0 B).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (ha z (closedBall_subset_closedBall (by linarith) hz)).differentiableAt)
    hu hy hx

theorem arm_control (B : ℝ) :
    ∃ C > 0, ∀ᶠ N : ℕ in atTop, ∀ γ, Arc N B γ →
      ∀ x ∈ interval, ∀ y ∈ interval, |x-y| ≤
        C*(N:ℝ)^3 * dist (OuterBridge.plane N (γ x)) (OuterBridge.plane N (γ y)) := by
  obtain ⟨C,hC,h⟩ := distortion B
  refine ⟨C,hC,?_⟩
  filter_upwards [h,MeridianArc.scale B] with N hn hs
  intro γ hg x hx y hy
  have h₁ := hn.2 _ (mem_closedBall_zero_iff.mpr (hg.bounded _ hx))
    _ (mem_closedBall_zero_iff.mpr (hg.bounded _ hy))
  have h₂ := (hs _ _ (hg.bounded _ hx) (hg.bounded _ hy)).1
  rw [picture,picture,hg.equation x hx,hg.equation y hy,dist_neg_neg,dist_eq_norm,
    sq_sub_sq,Complex.norm_mul,← ofReal_sub,← ofReal_add,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs] at h₁
  rw [mul_assoc]
  have hl : 1 ≤ |x+y| := by
    linarith [show (1:ℝ)/2 ≤ x from hx.1,show (1:ℝ)/2 ≤ y from hy.1,le_abs_self (x+y)]
  exact (le_mul_of_one_le_left (abs_nonneg _) hl).trans (h₁.trans
    (mul_le_mul_of_nonneg_left (by linarith [dist_nonneg (x := γ x) (y := γ y)]) hC.le))

end LeanLibrary.TransitBounds
