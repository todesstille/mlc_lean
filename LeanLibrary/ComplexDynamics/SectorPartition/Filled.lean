module

public import LeanLibrary.ComplexDynamics.SectorPartition.Defs

public section

namespace LeanLibrary.SectorPartition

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

theorem filled_fan {g : ℂ → ℂ} {c x y : ℂ} {p : ℕ} {U V : ℕ → ℂ} {d : ℕ → ℝ}
    (h : SectorFan c g x p U V d) (hy : y ∈ filled c) (hn : y ≠ x) :
    ∀ i < p, y ∈ offPair g (U i) (V i) x := by
  -- BEGIN PROOF
  intro i hi
  have hp := h.data i hi
  exact filled_off_pair hp.left hp.right hy hn
  -- END PROOF

end LeanLibrary.SectorPartition
