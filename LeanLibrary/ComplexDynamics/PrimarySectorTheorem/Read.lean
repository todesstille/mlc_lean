module

public import LeanLibrary.ComplexDynamics.PrimarySectorTheorem.Defs

public section

namespace LeanLibrary.PrimarySectorTheorem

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

theorem read_side {p : ℕ} {rev : Bool} {H : Set ℂ} {c : ℂ}
    (h : ClosedLimb p rev H) (hc : c ∈ primarySide p rev H) :
    c ∈ mandelbrotSet ∧ quadraticMap c (alphaPoint c) = alphaPoint c ∧
    alphaPoint c ≠ 0 ∧ ∀ i < p, RayEnd c (seriesAt c) (edgeAt p rev i) (alphaPoint c) := by
  -- BEGIN PROOF
  obtain ⟨hm, hn, hf, _, _, hr⟩ := h.2.2.2.2 c hc
  refine ⟨hm, hf, hn, ?_⟩
  intro i hi
  refine ⟨chosen_chart hm, direction_norm _, ?_⟩
  exact (hr _).mpr ⟨i, hi, rfl⟩
  -- END PROOF

end LeanLibrary.PrimarySectorTheorem
