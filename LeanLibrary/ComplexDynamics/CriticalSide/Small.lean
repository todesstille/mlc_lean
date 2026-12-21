module

public import LeanLibrary.ComplexDynamics.CriticalSide.Defs

public section

namespace LeanLibrary.CriticalSide

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation
open LeanLibrary.AngularLog
open LeanLibrary.BoundaryLogDescent
open LeanLibrary.DistinctLandingDensity LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.MinimumArc LeanLibrary.SectorCuts LeanLibrary.RayOrder
open LeanLibrary.JuliaExpansion
open LeanLibrary.RoomSeparation
open LeanLibrary.SectorFrontier LeanLibrary.DisjointSheets
open LeanLibrary.CutNesting
open LeanLibrary.RoomProjection
open LeanLibrary.FiniteRoomTree
open LeanLibrary.SectorBiholomorphism LeanLibrary.CriticalCut LeanLibrary.SmallSectorOpposite
open LeanLibrary.SemicircleLift

theorem narrow_without_zero {g : ℂ → ℂ} {c x u v : ℂ} {d : ℝ} (h : Cut c g x u v)
    (hd : angularWidth u v d) (he : d ≠ 1/2) (hz : (0:ℂ) ∉ raySector g x u v) : d < 1/2 := by
  -- BEGIN PROOF
  exact lt_of_le_of_ne (le_of_not_gt fun hw => hz (critical_sector h.pair hd hw).1) he
  -- END PROOF

end LeanLibrary.CriticalSide
