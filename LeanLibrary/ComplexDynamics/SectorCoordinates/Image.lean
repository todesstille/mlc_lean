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

theorem angular_image {g : ℂ → ℂ} {c x : ℂ} {a b : ℝ}
    (h : LandingPair c g x (direction a) (direction b)) (hu : b < a+1) :
    angularChart g '' openStrip a b ⊆ raySector g x (direction a) (direction b) ∩ outside c := by
  -- BEGIN PROOF
  rintro z ⟨⟨t, r⟩, ht, rfl⟩
  have ht' : (a < t ∧ t < b) ∧ 0 < r := ht
  exact ⟨between_rays h ht'.1.1 ht'.1.2 hu ht'.2,
    h.left.chart.bijective.mapsTo (ray_arg (direction_norm t) ht'.2).1⟩
  -- END PROOF

end LeanLibrary.SectorCoordinates
