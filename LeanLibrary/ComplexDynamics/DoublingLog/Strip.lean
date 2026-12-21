module

public import LeanLibrary.ComplexDynamics.DoublingLog.Defs

public section

namespace LeanLibrary.DoublingLog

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

theorem exp_strip {w : ℂ} {T : ℝ} : Complex.exp w ∈ collar T ↔ w ∈ logStrip T := by
  -- BEGIN PROOF
  change (Complex.exp w ∈ unitBall ∧ Complex.exp w ∉ ({0} : Set ℂ)) ∧
    -Real.log ‖Complex.exp w‖ < T ↔ -T < w.re ∧ w.re < 0
  rw [unitBall, mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff, Real.log_exp,
    mem_singleton_iff]
  constructor
  · rintro ⟨⟨hw, _⟩, ht⟩
    exact ⟨by linarith, hw⟩
  · rintro ⟨ht, hw⟩
    exact ⟨⟨hw, Complex.exp_ne_zero w⟩, by linarith⟩
  -- END PROOF

end LeanLibrary.DoublingLog
