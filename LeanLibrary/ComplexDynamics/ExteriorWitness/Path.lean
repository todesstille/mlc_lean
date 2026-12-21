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

theorem compact_path {D : Set ℂ} {z w : ℂ} (ho : IsOpen D) (hc : IsConnected D)
    (hz : z ∈ D) (hw : w ∈ D) :
    ∃ L : Set ℂ, IsCompact L ∧ IsConnected L ∧ L ⊆ D ∧ z ∈ L ∧ w ∈ L := by
  -- BEGIN PROOF
  obtain ⟨γ, hγ⟩ := (ho.isConnected_iff_isPathConnected.mp hc).joinedIn z hz w hw
  refine ⟨range γ, isCompact_range γ.continuous, isConnected_range γ.continuous, ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact hγ t
  · exact ⟨0, γ.source⟩
  · exact ⟨1, γ.target⟩
  -- END PROOF

end LeanLibrary.ExteriorWitness
