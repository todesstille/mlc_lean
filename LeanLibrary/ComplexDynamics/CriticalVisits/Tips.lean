module

public import LeanLibrary.ComplexDynamics.CriticalVisits.Defs

public section

namespace LeanLibrary.CriticalVisits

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
open LeanLibrary.MovingReturnBoundary
open LeanLibrary.SectorExterior LeanLibrary.ParameterRayCuts LeanLibrary.NestedWakes
open LeanLibrary.ExteriorWitness
open LeanLibrary.SectorCoordinates
open LeanLibrary.WindowTransport
open LeanLibrary.ReturnBoundary LeanLibrary.ProperComponent
open LeanLibrary.ReturnMembership
open LeanLibrary.CenterPolynomial LeanLibrary.TrappedReturn LeanLibrary.OrbitCut

theorem hit_tip {c x y : ℂ} {a b : ℝ} {m j : ℕ} {U : Set ℂ}
    (h : MarkedReturn c a b m x y U) (hz : returnSample m j c ∈ filled c)
    (ht : returnSample m j c ∈ frontier U) : returnSample m (j+1) c = x := by
  -- BEGIN PROOF
  have hm : returnSample m j c ∈ ({x, y} : Set ℂ) :=
    filled_tips h.gap h.piece ▸ ⟨ht, hz⟩
  rw [returnSample, Function.iterate_succ_apply']
  change (quadraticMap c)^[m + 1] (returnSample m j c) = x
  rcases hm with he | he
  · rw [he, Function.iterate_succ_apply']
    exact return_tip h.gap
  · rw [Set.mem_singleton_iff.mp he]
    exact h.piece.preimage
  -- END PROOF

end LeanLibrary.CriticalVisits
