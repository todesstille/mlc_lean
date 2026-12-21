module

public import LeanLibrary.ComplexDynamics.DisjointSheets.Defs

public section

namespace LeanLibrary.DisjointSheets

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
open LeanLibrary.ProperComponent

theorem common_sheet {A B E F : Set ℂ} {x : ℂ} (hd : Disjoint (closure A) (closure B))
    (he : x ∈ closure E) (hf : x ∈ closure F)
    (ha : E ⊆ A ∨ E ⊆ B) (hb : F ⊆ A ∨ F ⊆ B) :
    E ∪ F ⊆ A ∨ E ∪ F ⊆ B := by
  -- BEGIN PROOF
  rcases ha with hea | heb <;> rcases hb with hfa | hfb
  · exact Or.inl (union_subset hea hfa)
  · exact (Set.disjoint_left.mp hd (closure_mono hea he) (closure_mono hfb hf)).elim
  · exact (Set.disjoint_left.mp hd (closure_mono hfa hf) (closure_mono heb he)).elim
  · exact Or.inr (union_subset heb hfb)
  -- END PROOF

end LeanLibrary.DisjointSheets
