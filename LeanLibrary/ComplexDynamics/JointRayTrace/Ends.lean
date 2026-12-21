module

public import LeanLibrary.ComplexDynamics.JointRayTrace.Defs

public section

namespace LeanLibrary.JointRayTrace

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior

theorem every_end {g : ℂ → ℂ} {c : ℂ} (h : ContinuousLanding c g) (u : Angle) :
    RayEnd c g u (traceRay g u) := by
  -- BEGIN PROOF
  have hu := (circle_properties.2 (u : ℂ)).mp u.property
  exact ⟨h.chart, hu, h.landing u hu⟩
  -- END PROOF

end LeanLibrary.JointRayTrace
