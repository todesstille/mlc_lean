module

public import LeanLibrary.ComplexDynamics.SectorFrontier.Defs

public section

namespace LeanLibrary.SectorFrontier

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
open LeanLibrary.SectorCoordinates
open LeanLibrary.SectorComponents

theorem boundary_rays_close {g : ℂ → ℂ} {c x : ℂ} {a b t r : ℝ}
    (h : LandingPair c g x (direction a) (direction b))
    (ha : a < b) (hu : b < a+1) (ht : t = a ∨ t = b) (hr : 0 < r) :
    dynRay g (direction t) r ∈ closure (raySector g x (direction a) (direction b)) := by
  -- BEGIN PROOF
  have hm : MapsTo (fun s : ℝ => dynRay g (direction s) r) (Ioo a b)
      (raySector g x (direction a) (direction b)) :=
    fun _ hs => between_rays h hs.1 hs.2 hu hr
  apply hm.closure (angle_continuity h.left.chart hr)
  rw [closure_Ioo ha.ne]
  rcases ht with rfl | rfl
  · exact ⟨le_rfl, ha.le⟩
  · exact ⟨ha.le, le_rfl⟩
  -- END PROOF

end LeanLibrary.SectorFrontier
