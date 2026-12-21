module

public import LeanLibrary.ComplexDynamics.UnitFractionSectors.Sum
public import LeanLibrary.ComplexDynamics.UnitFractionSectors.Narrow
public import LeanLibrary.ComplexDynamics.UnitFractionSectors.Wide
public import LeanLibrary.ComplexDynamics.UnitFractionSectors.Width
public import LeanLibrary.ComplexDynamics.UnitFractionSectors.Square
public import LeanLibrary.ComplexDynamics.UnitFractionSectors.Period
public import LeanLibrary.ComplexDynamics.UnitFractionSectors.Balance
public import LeanLibrary.ComplexDynamics.UnitFractionSectors.Step
public import LeanLibrary.ComplexDynamics.UnitFractionSectors.Close

public section
noncomputable section

namespace LeanLibrary.UnitFractionSectors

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

theorem unit_fraction_cycle {g : ℂ → ℂ} {c x : ℂ} {p : ℕ} {rev : Bool}
    (hp : 1 < p) (hx : quadraticMap c x = x)
    (h : ∀ i < p, LandingPair c g x (startEdge p rev i) (endEdge p rev i)) :
    SectorCycle c g x p (startEdge p rev) (endEdge p rev) (sectorWidth p) := by
  have he := edge_period hp rev
  have hs := edge_next p rev
  exact ⟨⟨h,fun _ hi => edge_width hp hi rev,width_sum hp,edge_balance he⟩,
    hx,hp,fun _ hi => width_narrow hp hi,width_wide hp,fun i _ => edge_step hs i,
    edge_close hp he hs⟩

end LeanLibrary.UnitFractionSectors
