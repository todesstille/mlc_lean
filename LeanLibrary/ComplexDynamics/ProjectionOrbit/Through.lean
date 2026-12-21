module

public import LeanLibrary.ComplexDynamics.ProjectionOrbit.Defs

public section

namespace LeanLibrary.ProjectionOrbit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation
open LeanLibrary.AngularLog
open LeanLibrary.BoundaryLogDescent
open LeanLibrary.DistinctLandingDensity LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.MinimumArc LeanLibrary.SectorCuts LeanLibrary.RayOrder
open LeanLibrary.JuliaExpansion
open LeanLibrary.RoomSeparation
open LeanLibrary.SectorFrontier LeanLibrary.DisjointSheets
open LeanLibrary.CutNesting
open LeanLibrary.RoomProjection
open LeanLibrary.FiniteRoomTree
open LeanLibrary.SectorBiholomorphism LeanLibrary.CriticalCut LeanLibrary.SmallSectorOpposite
open LeanLibrary.SemicircleLift
open LeanLibrary.CriticalSide
open LeanLibrary.TransportProjection

theorem image_exit {ι : Type} {c : ℂ} {g : ℂ → ℂ} {p : ι → ι → ℂ} {U : ι → Set ℂ}
    {σ : ι → ι} {o i : ι} {n : ℕ} (h : RoomCycle c U σ o n) (hp : Projects c g U p) {j : ι}
    (hne : i ≠ j) (hz : i ≠ o → Gate c g (U i) 0 (p i o)) :
    ∃ k, σ i ≠ k ∧ Faces c g (U (σ i)) (U k) (quadraticMap c (p i j)) := by
  -- BEGIN PROOF
  by_cases hc : i ≠ o ∧ p i j = p i o
  · have hval : c ∈ U (σ o) := by
      simpa [quadraticMap_def] using h.forward o h.first
    refine ⟨σ o, h.injective.ne hc.1, ?_⟩
    rw [hc.2]
    exact transport_critical (h.room i) (h.room (σ i)) (h.room (σ o)) (h.forward i) hval
      (hz hc.1)
  · refine ⟨σ j, h.injective.ne hne, ?_⟩
    apply transport_ordinary (h.room i) (h.room j) (h.room (σ i)) (h.room (σ j))
      (h.forward i) (h.forward j) (hp i j hne)
    by_cases hio : i = o
    · exact Or.inl (hio.symm ▸ h.first)
    · exact Or.inr ⟨p i o, hz hio, fun he => hc ⟨hio, he⟩⟩
  -- END PROOF

end LeanLibrary.ProjectionOrbit
