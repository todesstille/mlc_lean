module

public import LeanLibrary.ComplexDynamics.GreenContinuity.Defs

public section

namespace LeanLibrary.GreenContinuity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError

theorem approx_joint {n : ℕ} (h : Continuous (fun p : ℂ × ℂ => (quadraticMap p.1)^[n] p.2)) :
    Continuous (fun p : ℂ × ℂ => heightApprox n p.1 p.2) := by
  -- BEGIN PROOF
  have hc : Continuous (fun p : ℂ × ℂ => max 1 ‖(quadraticMap p.1)^[n] p.2‖) :=
    continuous_const.max h.norm
  have hn (p : ℂ × ℂ) : max 1 ‖(quadraticMap p.1)^[n] p.2‖ ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  exact continuous_const.mul (hc.log hn)
  -- END PROOF

end LeanLibrary.GreenContinuity
