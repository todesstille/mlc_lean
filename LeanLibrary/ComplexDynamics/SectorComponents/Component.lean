module

public import LeanLibrary.ComplexDynamics.SectorComponents.Defs

public section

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

theorem component_of_split {S T : Set ℂ} {y : ℂ} (hs : IsConnected S) (ho : IsOpen S) (ht : IsOpen T)
    (hd : Disjoint S T) (hy : y ∈ S) :
    connectedComponentIn (S ∪ T) y = S := by
  -- BEGIN PROOF
  have hy' := mem_connectedComponentIn (F := S ∪ T) (Or.inl hy)
  refine Subset.antisymm ?_ (hs.isPreconnected.subset_connectedComponentIn hy subset_union_left)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union ho ht hd
    (connectedComponentIn_subset (S ∪ T) y) ⟨y, hy', hy⟩
  -- END PROOF

end LeanLibrary.SectorComponents
