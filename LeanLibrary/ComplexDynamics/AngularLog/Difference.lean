module

public import LeanLibrary.ComplexDynamics.AngularLog.Defs

public section

namespace LeanLibrary.AngularLog

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation

theorem difference_family {g : ℂ → ℂ} (h : Continuous (closedFamily g)) (a : ℂ) :
    Continuous (diffFamily g a) := by
  -- BEGIN PROOF
  have ha : Continuous (fun w : Angle × unitInterval => radiusArg w.1 w.2) := by
    unfold radiusArg
    fun_prop
  exact h.sub (ha.mul continuous_const)
  -- END PROOF

end LeanLibrary.AngularLog
