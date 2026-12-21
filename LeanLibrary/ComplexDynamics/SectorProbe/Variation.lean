module

public import LeanLibrary.ComplexDynamics.SectorProbe.Defs

public section

namespace LeanLibrary.SectorProbe

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift
open LeanLibrary.RayComplement
open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.GermTransfer
open LeanLibrary.SectorExterior
open LeanLibrary.RationalLanding LeanLibrary.FixedRayCycle LeanLibrary.ExternalEscape LeanLibrary.FixedPointAccess LeanLibrary.FullPrimaryPortrait
open LeanLibrary.DistinctLandingDensity
open LeanLibrary.ExternalInfinity LeanLibrary.ExteriorCollar LeanLibrary.BoundaryParametrization

theorem angle_continuity {g : ℂ → ℂ} {c : ℂ} {t : ℝ} (h : ExteriorChart c g) (ht : 0 < t) :
    Continuous (fun a : ℝ => dynRay g (direction a) t) := by
  -- BEGIN PROOF
  have hc : Continuous (fun b : ℝ => radiusPoint (direction b) t) := by
    unfold radiusPoint direction
    fun_prop
  exact (analytic_external h.toExternalSeries).continuousOn.comp_continuous hc
    (fun a => (ray_arg (direction_norm a) ht).1)
  -- END PROOF

end LeanLibrary.SectorProbe
