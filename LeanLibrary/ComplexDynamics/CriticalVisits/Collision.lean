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

theorem tip_collision {c x y : ℂ} {a b : ℝ} {m j : ℕ} {U : Set ℂ}
    (h : MarkedReturn c a b m x y U) (he : returnSample m (j+1) c = x) :
    c ∈ collisionSet m j := by
  -- BEGIN PROOF
  have hf : (quadraticMap c)^[m + 1] x = x := by
    rw [Function.iterate_succ_apply']
    exact return_tip h.gap
  change returnSample m (j + 2) c = returnSample m (j + 1) c
  rw [he]
  change ((quadraticMap c)^[m + 1])^[(j + 1) + 1] c = x
  rw [Function.iterate_succ_apply']
  change (quadraticMap c)^[m + 1] (returnSample m (j + 1) c) = x
  rwa [he]
  -- END PROOF

end LeanLibrary.CriticalVisits
