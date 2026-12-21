module

public import LeanLibrary.ComplexDynamics.AngularLog.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.BoundaryLogDescent

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation
open LeanLibrary.AngularLog

def angularRatio (g : ℂ → ℂ) (a b : ℂ) (u : Angle) :=
  angularLog g a u - angularLog g b u

def boundaryAngles (g : ℂ → ℂ) (U : Set ℂ) : Set Angle :=
  {u | traceRay g u ∈ frontier U}

end LeanLibrary.BoundaryLogDescent
