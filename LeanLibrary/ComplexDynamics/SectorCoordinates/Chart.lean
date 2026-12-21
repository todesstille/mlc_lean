module

public import LeanLibrary.ComplexDynamics.SectorCoordinates.Defs

public section

namespace LeanLibrary.SectorCoordinates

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
open LeanLibrary.SectorProbe
open LeanLibrary.SectorBound
open LeanLibrary.TurnFactorization
open LeanLibrary.SectorDoubling
open LeanLibrary.OrientedSectors
open LeanLibrary.SmallSectorOpposite
open LeanLibrary.ExternalCoordinate
open LeanLibrary.SectorBiholomorphism
open LeanLibrary.RayOrder
open LeanLibrary.ExteriorSector

theorem angular_continuity {g : ℂ → ℂ} {c : ℂ} (h : ExteriorChart c g) (a b : ℝ) :
    ContinuousOn (angularChart g) (openStrip a b) := by
  -- BEGIN PROOF
  have harg : Continuous (fun p : ℝ × ℝ => radiusPoint (direction p.1) p.2) := by
    unfold radiusPoint direction
    fun_prop
  have hm : MapsTo (fun p : ℝ × ℝ => radiusPoint (direction p.1) p.2)
      (openStrip a b) puncturedBall :=
    fun p hp => (ray_arg (direction_norm p.1) hp.2).1
  exact (analytic_external h.toExternalSeries).continuousOn.comp harg.continuousOn hm
  -- END PROOF

end LeanLibrary.SectorCoordinates
