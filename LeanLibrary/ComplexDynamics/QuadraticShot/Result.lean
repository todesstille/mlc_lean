module

public import LeanLibrary.ComplexDynamics.QuadraticShot.Disks
public import LeanLibrary.ComplexDynamics.QuadraticDisplacement.Linear

/-! QuadraticShot — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.QuadraticShot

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
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

theorem below (h : param (angle m t) ∉ mandelbrotSet) : t.im < 0 := by
  by_contra! hi
  have ha : 0 ≤ (angle m t).im := by
    rw [angle,inv_im,sub_im,natCast_im,zero_sub,neg_neg]
    exact div_nonneg hi (normSq_nonneg _)
  apply h
  rcases ha.eq_or_lt with he|hl
  · exact (cardioid_limit (cardioid_boundary (by rw [turn_norm,← he,mul_zero,Real.exp_zero])
      cardioid_image)).1
  apply mainCardioid_subset_mandelbrotSet
  rw [cardioid_image]
  exact ⟨_,RotationTree.turn_inside hl,rfl⟩

/-- Uniform open holes for the quadratic. Every sufficiently large time
works, and one can place the hole on either side of the origin. -/
theorem both_sides :
    ∃ B > 0, ∃ d > 0, ∀ᶠ m : ℕ in atTop,
    ∃ x y : ℂ, x.re < -1 ∧ 1 < y.re ∧ ‖x‖ ≤ B ∧ ‖y‖ ≤ B ∧
      ∀ z ∈ closedBall x d ∪ closedBall y d,
        z.im < 0 ∧ param (angle m z) ∉ mandelbrotSet := by
  obtain ⟨s,⟨d,hd,h⟩,hs⟩ := (escape_disks.and (eventually_gt_atTop 4)).exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨k,hk⟩ := exists_nat_gt (2*s+2)
  refine ⟨2*s+k,by linarith, d,hd,?_⟩
  filter_upwards [eventually_ge_atTop (N+k)] with m hm
  obtain ⟨x,_,hx,hx'⟩ := hN m (by omega)
  obtain ⟨y,_,hy,hy'⟩ := hN (m-k) (by omega)
  have aux {w : ℂ} (hw : dist w (-(s:ℂ)) ≤ s/10^4) :
      -2*s ≤ w.re ∧ w.re < -1 ∧ ‖w‖ ≤ 2*s := by
    obtain ⟨hr,_,_,hu⟩ := disk (by linarith : 0 < s) (t := w)
      (mem_closedBall.mpr (by linarith))
    exact ⟨by linarith [(abs_le.mp (abs_re_le_norm w)).1],by linarith,hu⟩
  obtain ⟨_,hx₁,hx₂⟩ := aux hx
  obtain ⟨hy₁,_,hy₂⟩ := aux hy
  refine ⟨x,y+(k:ℂ),hx₁,by rw [add_re,natCast_re];linarith,by linarith,?_,?_⟩
  · exact (norm_add_le _ _).trans (by simp;linarith)
  intro z hz
  suffices hh : param (angle m z) ∉ mandelbrotSet from ⟨below hh,hh⟩
  rcases hz with h₁|h₂
  · exact hx' z h₁
  rw [show angle m z = angle (m-k) (z-k) by simp only [angle,Nat.cast_sub (by omega : k ≤ m)];congr 1;ring]
  exact hy' _ (by simpa only [mem_closedBall,dist_eq_norm,sub_sub,add_comm y] using h₂)

end LeanLibrary.QuadraticShot
