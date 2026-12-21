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

theorem image_overlap {A B S : Set ℂ} {c : ℂ}
    (hf : ∀ y z, quadraticMap c y = quadraticMap c z ↔ y = z ∨ y = -z)
    (hi : (S ∩ (quadraticMap c '' (A ∩ {y | -y ∈ A}) ∩ quadraticMap c '' B)).Nonempty) :
    ((quadraticMap c) ⁻¹' S ∩ (A ∩ B)).Nonempty := by
  -- BEGIN PROOF
  obtain ⟨w, hw, ⟨y, hy, hyw⟩, ⟨z, hz, hzw⟩⟩ := hi
  have hzS : quadraticMap c z ∈ S := hzw.symm ▸ hw
  refine ⟨z, hzS, ?_, hz⟩
  rcases (hf z y).mp (hzw.trans hyw.symm) with rfl | he
  · exact hy.1
  · exact he.symm ▸ hy.2
  -- END PROOF

end LeanLibrary.QuadraticPreimage
