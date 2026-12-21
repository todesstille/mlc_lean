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

theorem center_overlap {A B S : Set ℂ} {c : ℂ} (hc : c ∈ S) (hs : IsPreconnected S)
    (ho : IsOpenMap (quadraticMap c)) (ha : IsOpen A) (hb : IsOpen B)
    (he : S ⊆ quadraticMap c '' (A ∩ {y | -y ∈ A}) ∪ quadraticMap c '' B)
    (hz : (0:ℂ) ∈ A) (hn : ((quadraticMap c) ⁻¹' S ∩ B).Nonempty) :
    (S ∩ (quadraticMap c '' (A ∩ {y | -y ∈ A}) ∩ quadraticMap c '' B)).Nonempty := by
  -- BEGIN PROOF
  have hneg : IsOpen {y : ℂ | -y ∈ A} := ha.preimage continuous_neg
  refine hs _ _ (ho _ (ha.inter hneg)) (ho _ hb) he ?_ ?_
  · refine ⟨c, hc, 0, ⟨hz, ?_⟩, ?_⟩
    · change -(0 : ℂ) ∈ A
      rwa [neg_zero]
    · simp [quadraticMap_def]
  · obtain ⟨y, hyS, hyB⟩ := hn
    exact ⟨quadraticMap c y, hyS, y, hyB, rfl⟩
  -- END PROOF

end LeanLibrary.QuadraticPreimage
