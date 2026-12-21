module

public import LeanLibrary.ComplexDynamics.GreenError.Upper
public import LeanLibrary.ComplexDynamics.GreenError.Iterate
public import LeanLibrary.ComplexDynamics.GreenError.Limit
public import LeanLibrary.ComplexDynamics.GreenError.Pass
public import LeanLibrary.ComplexDynamics.GreenError.Lower
public import LeanLibrary.ComplexDynamics.GreenError.Error

public section
noncomputable section

namespace LeanLibrary.GreenError

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight

theorem height_error (n : ℕ) (c z : ℂ) :
    |potential c z - heightApprox n c z| ≤ ((2:ℝ)⁻¹)^n * logCost c := by
  apply scale_error
  have he := upper_to_limit (log_upper_iterate (log_step_upper c) ((quadraticMap c)^[n] z))
    (height_approx_limit c _)
  have hl := lower_log_size c ((quadraticMap c)^[n] z)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end LeanLibrary.GreenError
