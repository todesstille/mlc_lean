module

public import LeanLibrary.ComplexDynamics.WindowTransport.Defs

public section

namespace LeanLibrary.WindowTransport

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
open LeanLibrary.DiskRadical

theorem transport_one {c z : ℂ} {g f : ℂ → ℂ} {a b : ℝ}
    (hg : ExteriorChart c g) (hz : z ∈ puncturedBall)
    (hi : externalPoint g z ∈ angularWindow g a b) :
    externalPoint f z ∈ angularWindow f a b := by
  -- BEGIN PROOF
  obtain ⟨p, hp, he⟩ := hi
  have ht : 0 < p.2 := hp.2
  have hu := (ray_arg (direction_norm p.1) ht).1
  have hz' : radiusPoint (direction p.1) p.2 = z := hg.bijective.injOn hu hz he
  refine ⟨p, hp, ?_⟩
  change externalPoint f (radiusPoint (direction p.1) p.2) = externalPoint f z
  rw [hz']
  -- END PROOF

end LeanLibrary.WindowTransport
