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

theorem read_pair {g : ℂ → ℂ} {c x : ℂ} {p : ℕ} {rev : Bool}
    (hc : c ∈ mandelbrotSet) (hx : quadraticMap c x = x) (hn : x ≠ 0)
    (h : ∀ i ≤ p, RayEnd c g (edgeAt p rev i) x) :
    ∀ i < p, LandingPair c g x (startEdge p rev i) (endEdge p rev i) := by
  -- BEGIN PROOF
  have ho : AvoidsZero c x := fun n => (iterate_fixed hx n).symm ▸ hn
  intro i hi
  have ha := h i (by omega)
  have hb := h (i + 1) (by omega)
  cases rev
  · exact ⟨hc, ho, hn, ha, hb⟩
  · exact ⟨hc, ho, hn, hb, ha⟩
  -- END PROOF

end LeanLibrary.PrimarySectorTheorem
