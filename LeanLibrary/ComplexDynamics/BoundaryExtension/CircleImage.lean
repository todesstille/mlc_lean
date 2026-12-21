module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem image_circle {p : ℕ} {b : ℂ} {F : ℂ → ℂ}
    (hg : Uniformizes p (region p b) F)
    (hi : F '' closedDisk = closure (region p b))
    (he : ∀ l : ℂ, ‖l‖ = 1 → F l ∈ frontier (region p b)) :
    F '' sphere 0 1 = frontier (region p b) := by
  -- BEGIN PROOF
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact he l (by simpa only [mem_sphere, dist_zero_right] using hl)
  · intro hx
    have hcl : x ∈ F '' closedDisk := hi ▸ hx.1
    obtain ⟨l, hl, rfl⟩ := hcl
    have hle : ‖l‖ ≤ 1 := by simpa only [closedDisk, mem_closedBall, dist_zero_right] using hl
    have hnot : ¬ ‖l‖ < 1 := by
      intro hlt
      have hld : l ∈ disk := by simpa only [disk, mem_ball, dist_zero_right] using hlt
      exact hx.2 (hg.domain.interior_eq.symm ▸ hg.backward hld)
    exact ⟨l, by simpa only [mem_sphere, dist_zero_right] using hle.antisymm (le_of_not_gt hnot), rfl⟩
  -- END PROOF

end LeanLibrary.BoundaryExtension
