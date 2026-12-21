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

theorem angular_exp {g : ℂ → ℂ} {c a : ℂ} (h : ContinuousLanding c g) (ha : a ∈ filled c)
    {u : Angle} (hu : u ∈ accessDomain g a) :
    Complex.exp (angularLog g a u) = (u:ℂ)*(traceRay g u - a) := by
  -- BEGIN PROOF
  have he := every_end h u
  exact ray_log_endpoint he (log_off he (filled_off_ray he ha (Ne.symm hu)))
  -- END PROOF

end LeanLibrary.AngularLog
