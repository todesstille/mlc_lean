module

public import LeanLibrary.ComplexDynamics.EdgeFibers.Map
public import LeanLibrary.ComplexDynamics.EdgeFibers.Disjoint
public import LeanLibrary.ComplexDynamics.EdgeFibers.Cover
public import LeanLibrary.ComplexDynamics.EdgeFibers.Tips
public import LeanLibrary.ComplexDynamics.EdgeFibers.Trace
public import LeanLibrary.ComplexDynamics.EdgeFibers.Union

public section
noncomputable section

namespace LeanLibrary.EdgeFibers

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
open LeanLibrary.PrimarySectorTheorem
open LeanLibrary.SectorCuts
open LeanLibrary.CriticalCut
open LeanLibrary.QuadraticPreimage
open LeanLibrary.ConformalPullback
open LeanLibrary.QuadraticDegree
open LeanLibrary.ProperComponent
open LeanLibrary.DisjointSheets
open LeanLibrary.AngularWindows
open LeanLibrary.WindowPullback
open LeanLibrary.CentralWindows
open LeanLibrary.WindowSide
open LeanLibrary.CharacteristicGap
open LeanLibrary.OrbitCut
open LeanLibrary.CharacteristicBoundary
open LeanLibrary.ReturnPieces
open LeanLibrary.MilnorPullback
open LeanLibrary.ClosedBranch
open LeanLibrary.InnerDirections
open LeanLibrary.FourRayTips
open LeanLibrary.ReturnBoundary

variable {g : ℂ → ℂ} {c x y z : ℂ} {a b r t : ℝ} {m : ℕ} {U : Set ℂ}

theorem paired_edges (h : CharacteristicGap c g x a b m)
    (k : ReturnPiece c g x a b m 0 U) (hr : RegularOnClosure ((quadraticMap c)^[m]) U)
    (hi : r ∈ fourEdges a b m) (hj : t ∈ fourEdges a b m)
    (hl : RayEnd c g (direction r) y) (hs : RayEnd c g (direction t) z) (hn : y ≠ z)
    {w : ℝ} (he : direction (angleAfter (m+1) r) = direction w)
    (hf : direction (angleAfter (m+1) t) = direction w) :
    pullDomain ((quadraticMap c)^[m+1]) (closure U) (openRay g w) =
      openRay g r ∪ openRay g t :=
  ray_fiber hr (edge_in_closure h k hi) (edge_in_closure h k hj) (disjoint_rays hl hs hn)
    (ray_image hl.chart he) (ray_image hs.chart hf)

end LeanLibrary.EdgeFibers
