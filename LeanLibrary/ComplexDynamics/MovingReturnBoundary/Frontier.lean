module

public import LeanLibrary.ComplexDynamics.MovingReturnBoundary.Defs

public section

namespace LeanLibrary.MovingReturnBoundary

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ExternalSeries LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.UniformRayEnds
open LeanLibrary.CompactRayArc LeanLibrary.ExternalUniformization
open LeanLibrary.RegularRayLift
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.RayAvoidance
open LeanLibrary.ClosedRay LeanLibrary.CharacteristicGap LeanLibrary.InnerDirections LeanLibrary.EdgeFibers
open LeanLibrary.FourRayReturn LeanLibrary.GapParameters LeanLibrary.AngularWindows LeanLibrary.QuadraticDegree

theorem ends_frontier {c x y : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ}
    (h : MarkedReturn c a b m x y U) : frontier U = FourEnds c a b m x y := by
  -- BEGIN PROOF
  rw [h.piece.boundary]
  ext z
  simp only [fourRayBoundary, FourEnds, endTrace, openRay, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto
  -- END PROOF

end LeanLibrary.MovingReturnBoundary
