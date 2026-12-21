module

public import LeanLibrary.ComplexDynamics.HighContraction.Defs

public section

namespace LeanLibrary.HighContraction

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

theorem high_real {g : ℂ → ℂ} {z : ℂ} (hz : z ∈ seedDisk) (hs : realStart (g 0))
    (he : ‖g z - g 0‖ ≤ 8 * ‖z‖) : 3/4 ≤ (g z).re := by
  -- BEGIN PROOF
  have hn : ‖z‖ < (1 : ℝ) / 32 := mem_ball_zero_iff.mp hz
  exact approx_real hs (by linarith)
  -- END PROOF

end LeanLibrary.HighContraction
