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

theorem path_buffer {L D : Set ℂ} {z w : ℂ} (ho : IsOpen D)
    (hk : IsCompact L) (hc : IsConnected L) (hi : L ⊆ D) (hz : z ∈ L) (hw : w ∈ L) :
    ∃ K : Set ℂ, IsCompact K ∧ IsConnected K ∧ K ⊆ D ∧ K ∈ 𝓝 z ∧ K ∈ 𝓝 w := by
  -- BEGIN PROOF
  obtain ⟨r, hr, hR⟩ := Metric.isOpen_iff.mp ho z (hi hz)
  obtain ⟨s, hs, hS⟩ := Metric.isOpen_iff.mp ho w (hi hw)
  have hr' : 0 < r / 2 := by positivity
  have hs' : 0 < s / 2 := by positivity
  have hconn : IsConnected (L ∪ closedBall z (r / 2)) :=
    IsConnected.union ⟨z, hz, mem_closedBall_self hr'.le⟩ hc (isConnected_closedBall hr'.le)
  refine ⟨L ∪ closedBall z (r / 2) ∪ closedBall w (s / 2),
    (hk.union (isCompact_closedBall _ _)).union (isCompact_closedBall _ _), ?_, ?_, ?_, ?_⟩
  · exact IsConnected.union ⟨w, Or.inl hw, mem_closedBall_self hs'.le⟩ hconn
      (isConnected_closedBall hs'.le)
  · exact union_subset
      (union_subset hi ((closedBall_subset_ball (by linarith : r / 2 < r)).trans hR))
      ((closedBall_subset_ball (by linarith : s / 2 < s)).trans hS)
  · exact mem_of_superset (closedBall_mem_nhds z hr') (fun _ h => Or.inl (Or.inr h))
  · exact mem_of_superset (closedBall_mem_nhds w hs') (fun _ h => Or.inr h)
  -- END PROOF

end LeanLibrary.ExteriorWitness
