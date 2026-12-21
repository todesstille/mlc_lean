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

theorem inner_control {c x y : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ}
    (h : MarkedReturn c a b m x y U) (hd : deriv ((quadraticMap c)^[m+1]) y ≠ 0)
    (hl : UniformEnd c (direction a) x) (hr : UniformEnd c (direction b) x) :
    UniformEnd c (direction (leftInner a b m)) y ∧
    UniformEnd c (direction (rightInner a b m)) y := by
  -- BEGIN PROOF
  obtain ⟨hl', hr'⟩ := inner_return h.gap
  rw [angle_power] at hl' hr'
  refine ⟨pullback_uniform h.gap.landing.parameter h.piece.left.unit h.piece.left.landing
    h.piece.preimage hd ?_, pullback_uniform h.gap.landing.parameter h.piece.right.unit
    h.piece.right.landing h.piece.preimage hd ?_⟩
  · rw [hl']
    exact hr
  · rw [hr']
    exact hl
  -- END PROOF

end LeanLibrary.MovingReturnBoundary
