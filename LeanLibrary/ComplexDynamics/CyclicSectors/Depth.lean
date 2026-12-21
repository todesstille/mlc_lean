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

theorem cycle_filled {c : ℂ} (hc : c ∈ mandelbrotSet) (i : ℕ) :
    (quadraticMap c)^[i] c ∈ filled c := by
  -- BEGIN PROOF
  have hm : MapsTo (quadraticMap c) (filled c) (filled c) := by
    intro z hz
    by_contra hn
    exact outside_iff.mp ((outside_invariant c z).mp (outside_iff.mpr hn)) hz
  have hc' : c ∈ filled c := by
    simpa [quadraticMap] using hm (critical_filled hc)
  exact (hm.iterate i) hc'
  -- END PROOF

end LeanLibrary.CyclicSectors
