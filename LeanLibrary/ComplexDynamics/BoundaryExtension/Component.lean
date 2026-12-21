module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem slice_component {p : ℕ} {b l : ℂ} {r : ℝ} {F : ℂ → ℂ}
    (hc : ContinuousOn F (ball l r))
    (hm : MapsTo F (ball l r ∩ disk) (locus p))
    (he : ∃ u ∈ ball l r ∩ disk, F u ∈ region p b) :
    MapsTo F (ball l r ∩ disk) (region p b) := by
  -- BEGIN PROOF
  obtain ⟨u, hu, hub⟩ := he
  have hconv : Convex ℝ (ball l r ∩ disk) :=
    (convex_ball l r).inter (convex_ball (0 : ℂ) 1)
  have hpre := hconv.isPreconnected.image F (hc.mono inter_subset_left)
  have hsub := hpre.subset_connectedComponentIn ⟨u, hu, rfl⟩ hm.image_subset
  have hcomp : region p b = connectedComponentIn (locus p) (F u) :=
    connectedComponentIn_eq hub
  intro v hv
  rw [hcomp]
  exact hsub ⟨v, hv, rfl⟩
  -- END PROOF

end LeanLibrary.BoundaryExtension
