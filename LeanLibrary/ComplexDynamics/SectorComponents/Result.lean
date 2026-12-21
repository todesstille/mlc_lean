module

public import LeanLibrary.ComplexDynamics.SectorComponents.Split
public import LeanLibrary.ComplexDynamics.SectorComponents.Disjoint
public import LeanLibrary.ComplexDynamics.SectorComponents.Relative
public import LeanLibrary.ComplexDynamics.SectorComponents.Connected
public import LeanLibrary.ComplexDynamics.SectorComponents.Exclude
public import LeanLibrary.ComplexDynamics.SectorComponents.Component

public section
noncomputable section

namespace LeanLibrary.SectorComponents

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

variable {g : ℂ → ℂ} {c x u v y : ℂ} {a b d : ℝ}

theorem sector_join (h : LandingPair c g x u v) (hd : angularWidth u v d)
    (he : IsConnected (raySector g x u v ∩ outside c)) :
    IsConnected (raySector g x u v) := by
  obtain ⟨ho,hm⟩ := exterior_open_point h.left
  apply interior_connected he
  intro U V
  refine sector_witness (U := U) (V := V) (sector_is_open h) (sector_is_open (reverse_data h)) ho
    (sector_disjoint g x u v) (sector_excludes_tip h) ?_ hm
  intro z hn hz
  rw [← sector_split h hd]
  exact filled_off_pair h.left h.right (by by_contra ht; exact hz (outside_iff.mpr ht)) hn

theorem sector_connected (h : LandingPair c g x (direction a) (direction b))
    (ha : a < b) (hu : b < a+1) :
    IsConnected (raySector g x (direction a) (direction b)) :=
  sector_join h (direction_width ha hu) (sector_external_connected h ha hu)

theorem sector_component (h : LandingPair c g x (direction a) (direction b))
    (ha : a < b) (hu : b < a+1) (hy : y ∈ raySector g x (direction a) (direction b)) :
    connectedComponentIn (offPair g (direction a) (direction b) x) y =
      raySector g x (direction a) (direction b) := by
  rw [sector_split h (direction_width ha hu)]
  exact component_of_split (sector_connected h ha hu) (sector_is_open h)
    (sector_is_open (reverse_data h)) (sector_disjoint _ _ _ _) hy

end LeanLibrary.SectorComponents
