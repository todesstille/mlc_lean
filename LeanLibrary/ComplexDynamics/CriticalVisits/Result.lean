module

public import LeanLibrary.ComplexDynamics.CriticalVisits.Time
public import LeanLibrary.ComplexDynamics.CriticalVisits.Move
public import LeanLibrary.ComplexDynamics.CriticalVisits.Filled
public import LeanLibrary.ComplexDynamics.CriticalVisits.Nonzero
public import LeanLibrary.ComplexDynamics.CriticalVisits.Roots
public import LeanLibrary.ComplexDynamics.CriticalVisits.Tips
public import LeanLibrary.ComplexDynamics.CriticalVisits.Collision

public section
noncomputable section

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

theorem collisions_finite (m j : ℕ) : (collisionSet m j).Finite :=
  collision_finite (sample_time m) (collision_nonzero m j)

theorem sample_on_frontier {c x y : ℂ} {a b : ℝ} {m j : ℕ} {U : Set ℂ}
    (h : MarkedReturn c a b m x y U) (ht : returnSample m j c ∈ frontier U) :
    returnSample m (j+1) c = x ∧ c ∈ collisionSet m j := by
  have he := hit_tip h (sample_filled h.gap.landing.parameter m j (sample_time m j c)) ht
  exact ⟨he,tip_collision h he⟩

end LeanLibrary.CriticalVisits
