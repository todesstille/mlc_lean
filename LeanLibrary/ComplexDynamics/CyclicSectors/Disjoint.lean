module

public import LeanLibrary.ComplexDynamics.CyclicSectors.Defs

public section

namespace LeanLibrary.CyclicSectors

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

theorem filled_distinct_phases {g : ℂ → ℂ} {c x y : ℂ} {p i j : ℕ} {U V : ℕ → ℂ} {d : ℕ → ℝ}
    (h : SectorFan c g x p U V d) (hi : i < p) (hj : j < p) (hne : i ≠ j)
    (hy : y ∈ filled c) (ha : y ∈ closure (phaseSector g x U V i))
    (hb : y ∈ closure (phaseSector g x U V j)) : y = x := by
  -- BEGIN PROOF
  by_contra hn
  have ha' := (filled_sector_closure (h.data i hi) hy ha).resolve_left hn
  have hb' := (filled_sector_closure (h.data j hj) hy hb).resolve_left hn
  exact hne ((unique_filled_sector h hy hn).unique ⟨hi, ha'⟩ ⟨hj, hb'⟩)
  -- END PROOF

end LeanLibrary.CyclicSectors
