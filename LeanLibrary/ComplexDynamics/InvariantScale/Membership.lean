module

public import LeanLibrary.ComplexDynamics.InvariantScale.Defs

public section

namespace LeanLibrary.InvariantScale

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog

theorem band_iff {z : ℂ} {T : ℝ} (ht : 0 < T) :
    z ∈ midBand T ↔ z ∈ puncturedBall ∧ T/4 ≤ depth z ∧ depth z ≤ T/2 := by
  -- BEGIN PROOF
  change (Real.exp (-(T/2)) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp (-(T/4))) ↔
    z ∈ puncturedBall ∧ T/4 ≤ depth z ∧ depth z ≤ T/2
  constructor
  · intro ⟨hl, hu⟩
    have hn : z ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le hl)
    have hlt : Real.exp (-(T/4)) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hz : z ∈ puncturedBall := ⟨mem_ball_zero_iff.mpr (hu.trans_lt hlt), hn⟩
    rw [depth_radius hz, Real.exp_le_exp] at hl hu
    exact ⟨hz, by linarith, by linarith⟩
  · rintro ⟨hz, hl, hu⟩
    rw [depth_radius hz, Real.exp_le_exp, Real.exp_le_exp]
    exact ⟨by linarith, by linarith⟩
  -- END PROOF

end LeanLibrary.InvariantScale
