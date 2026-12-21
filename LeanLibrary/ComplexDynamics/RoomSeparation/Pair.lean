module

public import LeanLibrary.ComplexDynamics.RoomSeparation.Defs

public section

namespace LeanLibrary.RoomSeparation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation
open LeanLibrary.AngularLog
open LeanLibrary.BoundaryLogDescent
open LeanLibrary.DistinctLandingDensity LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.MinimumArc LeanLibrary.SectorCuts LeanLibrary.RayOrder
open LeanLibrary.JuliaExpansion

theorem cut_of_angles {g : ℂ → ℂ} {c a b : ℂ} {u v : Angle} (h : ContinuousLanding c g)
    (hc : c ∈ mandelbrotSet) (he : traceRay g u = traceRay g v)
    (ha : AvoidsZero c (traceRay g u) ∧ traceRay g u ≠ 0)
    (hn : angularRatio g a b u ≠ angularRatio g a b v) :
    Cut c g (traceRay g u) u v := by
  -- BEGIN PROOF
  have hr : RayEnd c g v (traceRay g u) := he.symm ▸ every_end h v
  refine ⟨⟨hc, ha.1, ha.2, every_end h u, hr⟩, ?_⟩
  intro huv
  exact hn (congrArg (angularRatio g a b) (Subtype.ext huv))
  -- END PROOF

end LeanLibrary.RoomSeparation
