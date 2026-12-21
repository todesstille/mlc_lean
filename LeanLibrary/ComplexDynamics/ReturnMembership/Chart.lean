module

public import LeanLibrary.ComplexDynamics.ReturnMembership.Defs

public section

namespace LeanLibrary.ReturnMembership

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
open LeanLibrary.DiskRadical

theorem transfer_label {c d x y v w z : ℂ} {a b : ℝ} {m : ℕ} {U V : Set ℂ}
    {Z : ℂ → ℂ} (h : MarkedReturn c a b m x y U) (k : MarkedReturn d a b m v w V)
    (hz : z ∈ puncturedBall)
    (hh : Z c ∈ closure U ↔ externalPoint (seriesAt c) z ∈ U)
    (ha : Z d ∉ frontier V ∧ (Z d ∈ closure V ↔ externalPoint (seriesAt d) z ∈ V)) :
    Z d ∉ frontier V ∧ (Z d ∈ closure V ↔ Z c ∈ closure U) := by
  -- BEGIN PROOF
  exact ⟨ha.1, ha.2.trans ((transport_windows h k hz).symm.trans hh.symm)⟩
  -- END PROOF

end LeanLibrary.ReturnMembership
