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

theorem outer_control {c x y : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ}
    (h : MarkedReturn c a b m x y U) :
    UniformEnd c (direction a) x ∧ UniformEnd c (direction b) x := by
  -- BEGIN PROOF
  have hl := period_of_return h.gap.leftReturn
  have hr := period_of_return h.gap.rightReturn
  exact ⟨repelling_end h.gap.landing.parameter hl.1 (Nat.succ_pos m) hl.2
    h.gap.landing.left.landing h.repels,
    repelling_end h.gap.landing.parameter hr.1 (Nat.succ_pos m) hr.2
      h.gap.landing.right.landing h.repels⟩
  -- END PROOF

end LeanLibrary.MovingReturnBoundary
