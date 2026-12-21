module

public import LeanLibrary.ComplexDynamics.ScaledIteration.Defs

public section

namespace LeanLibrary.ScaledIteration

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability
open LeanLibrary.HighSeriesLimit

theorem step_zero {c z : ℂ} (hz : z ∈ unitBall) (he : ∀ n : ℕ, ‖highIter c n z‖ ≤ ‖z‖^((2 : ℕ)^n)) :
    Tendsto (fun n => highIter c n z) atTop (𝓝 0) := by
  -- BEGIN PROOF
  refine squeeze_zero_norm he ?_
  simpa only [squareIter, norm_pow, norm_zero] using (square_iter_limit hz).norm
  -- END PROOF

end LeanLibrary.ScaledIteration
