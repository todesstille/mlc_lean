module

public import LeanLibrary.ComplexDynamics.SectorFrontier.Defs

public section

namespace LeanLibrary.SectorFrontier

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

theorem frontier_by_complement {S V : Set ℂ} (ho : IsOpen S) (hi : S ⊆ V) (hc : Vᶜ ⊆ closure S)
    (hh : ∀ y ∈ closure S, y ∈ V → y ∈ S) :
    frontier S = Vᶜ := by
  -- BEGIN PROOF
  rw [frontier, ho.interior_eq]
  exact Subset.antisymm (fun _ hy hv => hy.2 (hh _ hy.1 hv))
    (fun _ hy => ⟨hc hy, fun hs => hy (hi hs)⟩)
  -- END PROOF

end LeanLibrary.SectorFrontier
