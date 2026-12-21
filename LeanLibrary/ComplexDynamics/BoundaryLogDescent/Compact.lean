module

public import LeanLibrary.ComplexDynamics.BoundaryLogDescent.Defs

public section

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

theorem compact_angles {g : ℂ → ℂ} {c : ℂ} (h : ContinuousLanding c g) (U : Set ℂ) :
    IsCompact (boundaryAngles g U) := by
  -- BEGIN PROOF
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp circle_properties.1
  have hc : Continuous (fun u : Angle => traceRay g (u : ℂ)) :=
    h.continuous.domRestrict
  exact (isClosed_frontier.preimage hc).isCompact
  -- END PROOF

end LeanLibrary.BoundaryLogDescent
