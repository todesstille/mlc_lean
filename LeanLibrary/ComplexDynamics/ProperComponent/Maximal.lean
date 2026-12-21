module

public import LeanLibrary.ComplexDynamics.ProperComponent.Defs

public section

namespace LeanLibrary.ProperComponent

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
open LeanLibrary.SectorFrontier
open LeanLibrary.SectorPartition
open LeanLibrary.CyclicSectors
open LeanLibrary.UnitFractionOrbit LeanLibrary.SignedRayPortrait LeanLibrary.LiftedPortrait
open LeanLibrary.UnitFractionSectors
open LeanLibrary.SignedPrimaryLimb LeanLibrary.CanonicalFixedMarks LeanLibrary.CanonicalRays
open LeanLibrary.MarkedPrimaryLimb LeanLibrary.RayPersistence
open LeanLibrary.PrimarySectorTheorem
open LeanLibrary.SectorCuts
open LeanLibrary.CriticalCut
open LeanLibrary.QuadraticPreimage
open LeanLibrary.ConformalPullback
open LeanLibrary.QuadraticDegree

theorem proper_component {f : ℂ → ℂ} {U V : Set ℂ} (ho : IsOpen U) (hu : IsConnected U)
    (hm : MapsTo f U V) (hc : ∀ z ∈ closure U, f z ∈ V → z ∈ U)
    {z : ℂ} (hz : z ∈ U) : connectedComponentIn (f ⁻¹' V) z = U := by
  -- BEGIN PROOF
  refine Subset.antisymm ?_ (hu.isPreconnected.subset_connectedComponentIn hz hm)
  have hd : Disjoint U (closure U)ᶜ :=
    Set.disjoint_left.mpr fun _ hy hn => hn (subset_closure hy)
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union ho
    isClosed_closure.isOpen_compl hd ?_ ⟨z, mem_connectedComponentIn (hm hz), hz⟩
  intro y hy
  by_cases hy' : y ∈ closure U
  · exact Or.inl (hc y hy' (connectedComponentIn_subset (f ⁻¹' V) z hy))
  · exact Or.inr hy'
  -- END PROOF

end LeanLibrary.ProperComponent
