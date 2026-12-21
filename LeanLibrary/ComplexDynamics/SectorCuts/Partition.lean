module

public import LeanLibrary.ComplexDynamics.SectorCuts.Defs

public section

namespace LeanLibrary.SectorCuts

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

theorem cut_connected {S V A B : Set ℂ} (hs : IsPreconnected S) (hi : S ⊆ V)
    (he : V = A ∪ B) (ha : IsOpen A) (hb : IsOpen B)
    (hd : Disjoint A B) (hn : (S ∩ A).Nonempty) : S ⊆ A := by
  -- BEGIN PROOF
  have hdis : S ∩ (A ∩ B) = ∅ := by
    rw [Set.disjoint_iff_inter_eq_empty.mp hd, inter_empty]
  rw [he] at hi
  refine (isPreconnected_iff_subset_of_disjoint.mp hs A B ha hb hi hdis).resolve_right ?_
  rintro hB
  obtain ⟨z, hzS, hzA⟩ := hn
  exact Set.disjoint_left.mp hd hzA (hB hzS)
  -- END PROOF

end LeanLibrary.SectorCuts
