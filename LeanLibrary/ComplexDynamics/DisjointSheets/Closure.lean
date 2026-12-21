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

theorem closure_separation {A B : Set ℂ} (ha : IsOpen A) (hb : IsOpen B)
    (hd : Disjoint A B) (hf : Disjoint (frontier A) (frontier B)) :
    Disjoint (closure A) (closure B) := by
  -- BEGIN PROOF
  have hab : closure A ⊆ Bᶜ :=
    closure_minimal (fun _ hx hy => Set.disjoint_left.mp hd hx hy) hb.isClosed_compl
  have hba : closure B ⊆ Aᶜ :=
    closure_minimal (fun _ hy hx => Set.disjoint_left.mp hd hx hy) ha.isClosed_compl
  rw [Set.disjoint_left]
  intro z hzA hzB
  refine (Set.disjoint_left.mp hf) (a := z) ?_ ?_
  · rw [frontier, ha.interior_eq]
    exact ⟨hzA, hba hzB⟩
  · rw [frontier, hb.interior_eq]
    exact ⟨hzB, hab hzA⟩
  -- END PROOF

end LeanLibrary.DisjointSheets
