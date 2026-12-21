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

theorem cycle_start {g : ℂ → ℂ} {c x : ℂ} {p : ℕ} {U V : ℕ → ℂ} {d : ℕ → ℝ}
    (h : SectorCycle c g x p U V d) :
    (0:ℂ) ∈ phaseSector g x U V (p-1) ∧ c ∈ phaseSector g x U V 0 := by
  -- BEGIN PROOF
  have hp := h.period
  have hlast : p - 1 < p := by omega
  obtain ⟨hzero, hc⟩ := critical_sector (h.data _ hlast) (h.widths _ hlast) h.wide
  rw [h.fixed, ← h.wrap.1, ← h.wrap.2] at hc
  exact ⟨hzero, hc⟩
  -- END PROOF

end LeanLibrary.CyclicSectors
