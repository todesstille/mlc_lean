module

public import LeanLibrary.ComplexDynamics.CriticalCut.Defs

public section

namespace LeanLibrary.CriticalCut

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

theorem critical_branch {g : ℂ → ℂ} {c x u v : ℂ} {d : ℝ} (h : LandingPair c g x u v)
    (hd : angularWidth u v d) (hs : d < 1/2) :
    c ∈ valueSector c g x u v ∧ (0:ℂ) ∈ criticalPiece c g x u v := by
  -- BEGIN PROOF
  have hw : (1 : ℝ) / 2 < 1 - d := by linarith
  have hc : c ∈ valueSector c g x u v :=
    (critical_sector (reverse_data h) (width_reverse hd) hw).2
  refine ⟨hc, ?_⟩
  simpa only [criticalPiece, mem_preimage, quadraticMap_def, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_add] using hc
  -- END PROOF

end LeanLibrary.CriticalCut
