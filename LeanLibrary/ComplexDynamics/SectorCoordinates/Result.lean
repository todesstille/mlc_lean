module

public import LeanLibrary.ComplexDynamics.SectorCoordinates.Radius
public import LeanLibrary.ComplexDynamics.SectorCoordinates.Period
public import LeanLibrary.ComplexDynamics.SectorCoordinates.Interior
public import LeanLibrary.ComplexDynamics.SectorCoordinates.Chart
public import LeanLibrary.ComplexDynamics.SectorCoordinates.Strip
public import LeanLibrary.ComplexDynamics.SectorCoordinates.Image

public section
noncomputable section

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

variable {g : ℂ → ℂ} {c x : ℂ} {a b : ℝ}

theorem sector_chart (h : LandingPair c g x (direction a) (direction b))
    (ha : a < b) (hu : b < a+1) :
    raySector g x (direction a) (direction b) ∩ outside c =
      angularChart g '' openStrip a b := by
  refine Subset.antisymm ?_ (angular_image h hu)
  rintro z ⟨hz,he⟩
  obtain ⟨t,r,hr,ht⟩ := exterior_angle h.left.chart he (fun _ hw => polar_direction hw)
  obtain ⟨q,hq,hw⟩ := lift_angle t a
  rw [← hw] at ht
  rw [← ht] at hz
  have hi := angle_inside h ha hq hr hz (on_boundary_ray h.left hr) (on_boundary_ray h.right hr)
  exact ⟨(q,r),⟨hi,hr⟩,ht⟩

theorem sector_external_connected (h : LandingPair c g x (direction a) (direction b))
    (ha : a < b) (hu : b < a+1) :
    IsConnected (raySector g x (direction a) (direction b) ∩ outside c) := by
  rw [sector_chart h ha hu]
  exact (strip_connected ha).image _ (angular_continuity h.left.chart a b)

end LeanLibrary.SectorCoordinates
