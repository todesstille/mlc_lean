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

theorem numerator_limit {g : ℂ → ℂ} {c z : ℂ} (h : ExternalSeries c g) (hz : z ∈ puncturedBall) :
    Tendsto (fun n => g (squareIter n z)) atTop (𝓝 1) := by
  -- BEGIN PROOF
  have hc := (h.analytic 0 (mem_ball_self zero_lt_one)).continuousAt
  rw [← h.normalized]
  exact hc.tendsto.comp (square_iter_limit hz.1)
  -- END PROOF

end LeanLibrary.ExternalPotential
