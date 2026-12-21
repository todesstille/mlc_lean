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

theorem sample_time (m j : ℕ) (c : ℂ) :
    returnSample m j c = (quadraticMap c)^[(m+1)*j+1] 0 := by
  -- BEGIN PROOF
  rw [returnSample, iterate_succ_apply, iterate_mul]
  simp only [quadraticMap_def c 0, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
  -- END PROOF

end LeanLibrary.CriticalVisits
