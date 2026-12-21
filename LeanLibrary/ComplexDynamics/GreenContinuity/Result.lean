module

public import LeanLibrary.ComplexDynamics.GreenContinuity.Orbit
public import LeanLibrary.ComplexDynamics.GreenContinuity.Step
public import LeanLibrary.ComplexDynamics.GreenContinuity.Uniform
public import LeanLibrary.ComplexDynamics.GreenContinuity.Argument
public import LeanLibrary.ComplexDynamics.GreenContinuity.Radius
public import LeanLibrary.ComplexDynamics.GreenContinuity.Interior
public import LeanLibrary.ComplexDynamics.GreenContinuity.Exterior

public section
noncomputable section

namespace LeanLibrary.GreenContinuity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError

theorem continuous_green_pair :
    Continuous (fun p : ℂ × ℂ => potential p.1 p.2) :=
  continuous_of_close (A := fun n p => heightApprox n p.1 p.2)
    (fun n => approx_joint (orbit_joint n)) (fun p _ he => height_local_error p he)

theorem continuous_parameter_height : Continuous parameterHeight :=
  (radii_continuous continuous_green_pair).1

theorem continuous_basin_radius : Continuous basinRadius :=
  (radii_continuous continuous_green_pair).2.1

theorem radius_outside {c : ℂ} (hc : c ∉ mandelbrotSet) :
    0 < basinRadius c ∧ basinRadius c < 1 :=
  exterior_radius hc (radius_iff c)

end LeanLibrary.GreenContinuity
