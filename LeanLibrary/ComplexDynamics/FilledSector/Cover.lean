module

public import LeanLibrary.ComplexDynamics.FilledSector.Defs

public section

namespace LeanLibrary.FilledSector

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.ExteriorWitness LeanLibrary.DecreasingContinua
open LeanLibrary.NestedPlaneHulls
open LeanLibrary.CharacteristicGap LeanLibrary.ClosedRay LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.SectorCoordinates LeanLibrary.SectorFrontier LeanLibrary.SectorCuts
open LeanLibrary.ExteriorSector LeanLibrary.SectorExterior LeanLibrary.FiniteBoundary LeanLibrary.DynamicalRays
open LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm LeanLibrary.ClosedReturnMap LeanLibrary.FourRayReturn

theorem cover_away {g : ℂ → ℂ} {c x : ℂ} {a b : ℝ} {m : ℕ}
    (h : CharacteristicGap c g x a b m) :
    (sectorBase c x g a b)ᶜ ⊆ outside c ∪ oppositeSide g x a b := by
  -- BEGIN PROOF
  intro z hz
  by_cases hf : z ∈ filled c
  · have hn : z ≠ x := by
      intro he
      subst z
      apply hz
      refine ⟨frontier_subset_closure ?_, hf⟩
      rw [outer_boundary h]
      exact Or.inl (mem_singleton x)
    have hp := filled_off_pair h.landing.left h.landing.right hf hn
    rw [sector_split h.landing (direction_width h.lower h.upper)] at hp
    exact Or.inr (hp.resolve_left (fun hs => hz ⟨subset_closure hs, hf⟩))
  · exact Or.inl (outside_iff.mpr hf)
  -- END PROOF

end LeanLibrary.FilledSector
