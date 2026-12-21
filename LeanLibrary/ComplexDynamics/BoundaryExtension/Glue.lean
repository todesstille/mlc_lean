module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem glue_balls (r : closedDisk → ℝ) (F : closedDisk → ℂ → ℂ)
    (h : ∀ l m : closedDisk, ∀ w ∈ ball (l : ℂ) (r l) ∩ ball (m : ℂ) (r m), F l w = F m w) :
    ∃ G : ℂ → ℂ, ∀ l : closedDisk, EqOn G (F l) (ball (l : ℂ) (r l)) := by
  -- BEGIN PROOF
  classical
  let G (w : ℂ) : ℂ :=
    if hw : ∃ l : closedDisk, w ∈ ball (l : ℂ) (r l) then F hw.choose w else 0
  refine ⟨G, ?_⟩
  intro l w hw
  have hex : ∃ m : closedDisk, w ∈ ball (m : ℂ) (r m) := ⟨l, hw⟩
  dsimp only [G]
  rw [dif_pos hex]
  exact h hex.choose l w ⟨hex.choose_spec, hw⟩
  -- END PROOF

end LeanLibrary.BoundaryExtension
