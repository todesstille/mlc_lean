module

public import LeanLibrary.ComplexDynamics.PrimitiveDynamicAccess.Defs

public section

namespace LeanLibrary.PrimitiveDynamicAccess

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion
open LeanLibrary.HalfPlanePullback
open LeanLibrary.QuadraticContact LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.PetalPullback
open LeanLibrary.ImmediateCriticalValue
open LeanLibrary.InteriorRooms
open LeanLibrary.ClosedReturnMap LeanLibrary.ParabolicRoots LeanLibrary.PeriodicPointAccess
open LeanLibrary.PetalPhases
open LeanLibrary.PrimitiveAccessPair
open LeanLibrary.RoomPhaseRigidity
open LeanLibrary.FiniteRoomTree LeanLibrary.ProjectionOrbit
open LeanLibrary.PhaseIndex
open LeanLibrary.CriticalRoomCycle
open LeanLibrary.ParabolicAccessPeriod LeanLibrary.PrimitiveAccessPair LeanLibrary.ParabolicTails
open LeanLibrary.CanonicalRays LeanLibrary.BoundaryParametrization LeanLibrary.FullPrimaryPortrait
open LeanLibrary.ExternalEscape LeanLibrary.PeriodicDirections LeanLibrary.RootAccess LeanLibrary.RoomReturnOrder

theorem model_of_tails {n : ℕ} {c x : ℂ} (h : UnitTime c x n) (hr : Parabolic n c)
    (hu : UnitReturn c x n) : RayModel c (seriesAt c) := by
  -- BEGIN PROOF
  have hc := parabolic_in_set hr
  obtain ⟨ht, hz⟩ := parabolic_landing_data hc h
  exact ⟨hc, ht, parabolic_tails ht.chart.toExternalSeries hu, hz⟩
  -- END PROOF

end LeanLibrary.PrimitiveDynamicAccess
