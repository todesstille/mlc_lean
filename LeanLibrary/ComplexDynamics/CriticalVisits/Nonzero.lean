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

theorem collision_nonzero (m j : ℕ) :
    centerPolynomial ((m+1)*(j+2)+1) - centerPolynomial ((m+1)*(j+1)+1) ≠ 0 := by
  -- BEGIN PROOF
  intro he
  have hd := congrArg Polynomial.natDegree (sub_eq_zero.mp he)
  rw [center_degree, center_degree] at hd
  have hlt : (m + 1) * (j + 1) < (m + 1) * (j + 2) :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.succ_pos m)
  exact (pow_lt_pow_right₀ (by decide : (1 : ℕ) < 2) hlt).ne' hd
  -- END PROOF

end LeanLibrary.CriticalVisits
