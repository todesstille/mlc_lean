module

public import LeanLibrary.ComplexDynamics.JointRayTrace.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.AngularLog

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation

def angularLog (g : ℂ → ℂ) (a : ℂ) (u : Angle) :=
  rayLog g u (traceRay g u) a 1

def accessDomain (g : ℂ → ℂ) (a : ℂ) := {u : Angle | traceRay g u ≠ a}

def diffFamily (g : ℂ → ℂ) (a : ℂ) (w : Angle × unitInterval) :=
  rayDifference g w.1 (traceRay g w.1) a w.2

end LeanLibrary.AngularLog
