module

public import LeanLibrary.ComplexDynamics.ClosedComponents.Defs

public section

namespace LeanLibrary.ClosedComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles

theorem injective_closed {p : ℕ} {b : ℂ} {F : ℂ → ℂ} (h : Extends p b F)
    (hi : InjOn F (sphere 0 1)) : InjOn F closedDisk := by
  -- BEGIN PROOF
  have hdis {x y : ℂ} (hx : x ∈ disk) (hy : y ∈ sphere (0 : ℂ) 1) (he : F x = F y) :
      False := by
    have hfx : F x ∈ region p b := h.inside.backward hx
    have hfy : F y ∈ frontier (region p b) := h.circle ▸ mem_image_of_mem F hy
    exact hfy.2 (he ▸ mem_interior_iff_mem_nhds.mpr (h.inside.domain.mem_nhds hfx))
  have hsplit {x : ℂ} (hx : x ∈ closedDisk) : x ∈ disk ∨ x ∈ sphere (0 : ℂ) 1 := by
    simpa only [closedDisk, disk, mem_closedBall, mem_ball, mem_sphere] using
      (show dist x 0 ≤ 1 from hx).lt_or_eq
  intro x hx y hy he
  rcases hsplit hx with hx' | hx' <;> rcases hsplit hy with hy' | hy'
  · exact (h.inside.right hx').symm.trans ((congrArg (mu p) he).trans (h.inside.right hy'))
  · exact (hdis hx' hy' he).elim
  · exact (hdis hy' hx' he.symm).elim
  · exact hi hx' hy' he
  -- END PROOF

end LeanLibrary.ClosedComponents
