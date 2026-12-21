module

public import LeanLibrary.ComplexDynamics.ParameterHeight.Radius
public import LeanLibrary.ComplexDynamics.ParameterHeight.Double
public import LeanLibrary.ComplexDynamics.ParameterHeight.Threshold
public import LeanLibrary.ComplexDynamics.ParameterHeight.Sequence
public import LeanLibrary.ComplexDynamics.ParameterHeight.Green
public import LeanLibrary.ComplexDynamics.ParameterHeight.Bound
public import LeanLibrary.ComplexDynamics.ParameterHeight.Zero

public section
noncomputable section

namespace LeanLibrary.ParameterHeight

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights

theorem height_lower {c z : ℂ} (ha : 2 ≤ ‖z‖) (hc : 2 * ‖c‖ ≤ ‖z‖^2) :
    Real.log (‖z‖/2) ≤ potential c z :=
  escape_green_lower ha (fun n => (escape_growth ha hc (fun _ hw hp => escape_step hw hp) n).2)

theorem scaled_bound (c : ℂ) : ‖scaledParameter c‖ ≤ 2 := by
  apply parameter_scaled_bound (basin_range c) (critical_height c).2
  intro hc
  exact height_lower (c := c) hc (by nlinarith)

end LeanLibrary.ParameterHeight
