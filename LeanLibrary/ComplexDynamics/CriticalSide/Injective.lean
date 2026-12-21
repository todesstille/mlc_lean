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

theorem injective_in_sector {g : ℂ → ℂ} {c x u v : ℂ} (h : Cut c g x u v)
    (ha : ∀ z ∈ closure (raySector g x u v), -z ∈ raySector g x v u) :
    InjOn (quadraticMap c) (closure (raySector g x u v)) := by
  -- BEGIN PROOF
  intro z hz w hw he
  simp only [quadraticMap_def, add_left_inj] at he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · exact he
  · have hh := ha w hw
    rw [← he] at hh
    rw [(cut_geometry h).2.2.2] at hz
    exact (hz hh).elim
  -- END PROOF

end LeanLibrary.CriticalSide
