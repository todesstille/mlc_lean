module

public import LeanLibrary.ComplexDynamics.ExteriorWitness.Defs

public section

namespace LeanLibrary.ExteriorWitness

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

theorem filled_properties {c a : ℂ} {g : ℂ → ℂ} {u : ℂ} (h : RayEnd c g u a) :
    IsClosed (filled c) ∧ (filled c)ᶜ.Nonempty := by
  -- BEGIN PROOF
  obtain ⟨w, hw, _⟩ := (exterior_open_point h).2
  exact ⟨(filled_compact c).isClosed, ⟨w, outside_iff.mp hw⟩⟩
  -- END PROOF

end LeanLibrary.ExteriorWitness
