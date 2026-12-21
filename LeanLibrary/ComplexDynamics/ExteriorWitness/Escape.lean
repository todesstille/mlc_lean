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

theorem piece_escapes {B K : Set ℂ} {z : ℂ} (hb : IsClosed B) (hk : IsClosed K)
    (hn : Kᶜ.Nonempty) (hz : z ∉ B)
    (hs : ∀ C : Set ℂ, IsOpen C → C.Nonempty → frontier C ⊆ B ∩ K →
      Disjoint C (B ∩ K) → (B ∩ K)ᶜ ⊆ C) :
    ∃ w ∈ connectedComponentIn Bᶜ z, w ∉ K := by
  -- BEGIN PROOF
  let C := connectedComponentIn Bᶜ z
  have hC : IsOpen C := hb.isOpen_compl.connectedComponentIn
  have hzC : z ∈ C := mem_connectedComponentIn (show z ∈ Bᶜ from hz)
  by_contra! h
  have hsub : C ⊆ K := h
  have hb' : frontier C ⊆ B ∩ K :=
    subset_inter (cut_edge hb) (frontier_subset_closure.trans (closure_minimal hsub hk))
  have hd : Disjoint C (B ∩ K) :=
    Set.disjoint_left.mpr fun _ hy hy' => (connectedComponentIn_subset _ _ hy) hy'.1
  obtain ⟨w, hw⟩ := hn
  exact hw (hsub (hs C hC ⟨z, hzC⟩ hb' hd (fun h => hw h.2)))
  -- END PROOF

end LeanLibrary.ExteriorWitness
