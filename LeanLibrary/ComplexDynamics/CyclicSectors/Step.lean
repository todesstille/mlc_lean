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

theorem cycle_step {g : ℂ → ℂ} {c x : ℂ} {p i : ℕ} {U V : ℕ → ℂ} {d : ℕ → ℝ}
    (h : SectorCycle c g x p U V d) (hi : i+1 < p) :
    ConformalStep c (phaseSector g x U V i) (phaseSector g x U V (i+1)) := by
  -- BEGIN PROOF
  have hi' : i < p := by omega
  obtain ⟨hu, hv⟩ := h.step i hi
  unfold phaseSector
  rw [hu, hv]
  simpa only [h.fixed] using small_sector_map (h.data i hi') (h.widths i hi') (h.narrow i hi)
  -- END PROOF

end LeanLibrary.CyclicSectors
