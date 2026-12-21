module

public import LeanLibrary.ComplexDynamics.RayBudget.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.JointRayTrace

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior

abbrev Angle := ↥directionsCircle

def radialValue (g : ℂ → ℂ) (u : Angle) (s : unitInterval) :=
  if s = 1 then traceRay g u else dynRay g u (-Real.log s.val)

def closedFamily (g : ℂ → ℂ) (w : Angle × unitInterval) :=
  closedNumerator g w.1 (traceRay g w.1) w.2

end LeanLibrary.JointRayTrace
