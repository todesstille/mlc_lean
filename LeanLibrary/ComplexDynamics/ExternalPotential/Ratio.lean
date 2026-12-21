module

public import LeanLibrary.ComplexDynamics.ExternalPotential.Defs

public section

namespace LeanLibrary.ExternalPotential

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

theorem log_quotient {g : ℂ → ℂ} {z : ℂ} {n : ℕ} (hz : z ∈ puncturedBall)
    (hx : 1 < ‖externalPoint g (squareIter n z)‖)
    (hs : ((2 : ℝ)⁻¹)^n * Real.log ‖squareIter n z‖ = Real.log ‖z‖) :
    ((2 : ℝ)⁻¹)^n * Real.log (max 1 ‖externalPoint g (squareIter n z)‖) =
      smallTerm g z n - Real.log ‖z‖ := by
  -- BEGIN PROOF
  have hn : squareIter n z ≠ 0 := by
    simpa only [mem_singleton_iff] using (square_iter_domain hz n).2
  have hg : g (squareIter n z) ≠ 0 := by
    intro he
    rw [externalPoint, he, zero_div, norm_zero] at hx
    norm_num at hx
  rw [max_eq_right hx.le, externalPoint, norm_div, Real.log_div (norm_ne_zero_iff.mpr hg)
    (norm_ne_zero_iff.mpr hn), mul_sub, hs, smallTerm]
  -- END PROOF

end LeanLibrary.ExternalPotential
