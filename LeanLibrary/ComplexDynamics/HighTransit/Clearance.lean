module

public import LeanLibrary.ComplexDynamics.DeckTransit.Result

/-! Uniform exclusion of all poles about the starting seam at large heights. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HighTransit

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

/-- A ball usable for a finite sequence of inverse translations. -/
theorem clear_ball (p : Passage h a D R ρ W) (hw : w ∈ strip)
    (ht : 64*(D+r) ≤ a⁻¹.re) (hh : 12*(D+r) ≤ |w.im|) (hr : 0 ≤ r) :
    closedBall (W w) r ⊆ theta a D := by
  obtain ⟨hs,h₀,h₁⟩ := p.control.start.safe hw
  have he (k : ℤ) : 2*(D+r) ≤ ‖W w-(k:ℂ)/a‖ := by
    by_cases hz : k = 0
    · rw [hz,Int.cast_zero,zero_div,sub_zero];linarith
    by_cases ho : k = 1
    · rw [ho,Int.cast_one,one_div];linarith
    have hu := mul_le_mul_of_nonneg_left (hs.free k hz ho) (norm_nonneg a⁻¹)
    rw [show ‖a⁻¹‖*(32*‖a‖*‖W w-(k:ℂ)/a‖) = 32*(‖a⁻¹‖*‖a‖)*‖W w-(k:ℂ)/a‖ by ring,
      norm_inv,inv_mul_cancel₀ (norm_ne_zero_iff.mpr p.control.input.nonzero),← norm_inv] at hu
    linarith [Complex.re_le_norm a⁻¹]
  intro v hv
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (ball_mem_nhds v (by linarith [p.range.large] : 0 < D)) ?_
  intro z hz hc
  obtain ⟨k,hk⟩ := mem_iUnion.mp hc
  have h := he k
  rw [← dist_eq_norm] at h
  have hd := mem_closedBall.mp hv
  rw [dist_comm] at hd
  have hd' := mem_ball.mp hz
  rw [dist_comm] at hd'
  linarith [dist_triangle4 (W w) v z ((k:ℂ)/a),mem_ball.mp hk]

end LeanLibrary.HighTransit
