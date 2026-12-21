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

theorem green_in_chart {g : ℂ → ℂ} {c z : ℂ} (h : ExternalSeries c g) (hz : z ∈ puncturedBall) (n : ℕ) :
    (quadraticPoly c).greenApprox n (externalPoint g z) =
      ((2 : ℝ)⁻¹)^n * Real.log (max 1 ‖externalPoint g (squareIter n z)‖) := by
  -- BEGIN PROOF
  rw [Polynomial.greenApprox_def, eval_quadraticPoly_eq_quadraticMap,
    external_iterate h hz (square_iter_domain hz) (fun i ↦ square_succ i z) n]
  simp
  -- END PROOF

end LeanLibrary.ExternalPotential
