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

theorem collision_finite {m j : ℕ}
    (ht : ∀ i c, returnSample m i c = (quadraticMap c)^[(m+1)*i+1] 0)
    (hn : centerPolynomial ((m+1)*(j+2)+1) - centerPolynomial ((m+1)*(j+1)+1) ≠ 0) :
    (collisionSet m j).Finite := by
  -- BEGIN PROOF
  classical
  let P := centerPolynomial ((m + 1) * (j + 2) + 1) - centerPolynomial ((m + 1) * (j + 1) + 1)
  apply P.roots.toFinset.finite_toSet.subset
  intro c hc
  change returnSample m (j + 2) c = returnSample m (j + 1) c at hc
  change c ∈ P.roots.toFinset
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (show P ≠ 0 from hn)]
  change P.eval c = 0
  dsimp only [P]
  rw [Polynomial.eval_sub, center_eval, center_eval, ← ht, ← ht, hc, sub_self]
  -- END PROOF

end LeanLibrary.CriticalVisits
