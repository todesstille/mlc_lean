module

public import LeanLibrary.ComplexDynamics.QuadraticPreimage.Defs

public section

namespace LeanLibrary.QuadraticPreimage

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

theorem image_cover {A B S : Set ℂ} {c : ℂ} (ha : Surjective (quadraticMap c))
    (hi : (quadraticMap c) ⁻¹' S ⊆ A ∪ B) :
    S ⊆ quadraticMap c '' (A ∩ {y | -y ∈ A}) ∪ quadraticMap c '' B := by
  -- BEGIN PROOF
  intro z hz
  obtain ⟨y, he⟩ := ha z
  have hn : quadraticMap c (-y) = z := by simpa [quadraticMap_def] using he
  rcases hi (show quadraticMap c y ∈ S from he.symm ▸ hz) with hy | hy
  · rcases hi (show quadraticMap c (-y) ∈ S from hn.symm ▸ hz) with hny | hny
    · exact Or.inl ⟨y, ⟨hy, hny⟩, he⟩
    · exact Or.inr ⟨-y, hny, hn⟩
  · exact Or.inr ⟨y, hy, he⟩
  -- END PROOF

end LeanLibrary.QuadraticPreimage
