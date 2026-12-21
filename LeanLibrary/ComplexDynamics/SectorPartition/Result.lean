module

public import LeanLibrary.ComplexDynamics.SectorPartition.Indicator
public import LeanLibrary.ComplexDynamics.SectorPartition.Balance
public import LeanLibrary.ComplexDynamics.SectorPartition.Count
public import LeanLibrary.ComplexDynamics.SectorPartition.Unique
public import LeanLibrary.ComplexDynamics.SectorPartition.Filled

public section
noncomputable section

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

variable {g : ℂ → ℂ} {c x y : ℂ} {p : ℕ} {U V : ℕ → ℂ} {d : ℕ → ℝ}

theorem count_sectors (h : SectorFan c g x p U V d)
    (hy : ∀ i < p, y ∈ offPair g (U i) (V i) x) :
    (sectorSet g x p U V y).card = 1 := by
  classical
  unfold sectorSet
  exact one_indicator h.total (fan_balance h y)
    (fun i hi => sector_indicator (h.data i hi) (h.widths i hi) (hy i hi))

theorem unique_filled_sector (h : SectorFan c g x p U V d)
    (hy : y ∈ filled c) (hn : y ≠ x) :
    ∃! i, i < p ∧ y ∈ phaseSector g x U V i := by
  classical
  exact unique_index (P := fun i => y ∈ phaseSector g x U V i)
    (count_sectors h (filled_fan h hy hn))

end LeanLibrary.SectorPartition
