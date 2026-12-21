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

theorem closed_product {g : ℂ → ℂ} {c : ℂ} (h : ∀ u : Angle, RayEnd c g u (traceRay g u))
    (w : Angle × unitInterval) (hw : 0 < w.2.val) :
    closedFamily g w = radiusArg w.1 w.2 * radialValue g w.1 w.2 := by
  -- BEGIN PROOF
  have hs := numerator_values (h w.1)
  unfold closedFamily
  by_cases he : w.2 = 1
  · rw [he, hs.2.1, (radius_ends (w.1 : ℂ)).2.1]
    simp [radialValue]
  · rw [hs.2.2 _ he, radialValue, ite_eq_right he]
    exact ray_as_radius g w.1 hw (h w.1).unit
  -- END PROOF

end LeanLibrary.JointRayTrace
