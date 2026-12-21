module

public import LeanLibrary.ComplexDynamics.ClosedComponents.Defs

public section

namespace LeanLibrary.ClosedComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles

theorem disk_limit {l : ℂ} {f : ℂ → ℂ} (hl : ‖l‖ = 1) (hc : ContinuousAt f l)
    (he : ∀ᶠ u in 𝓝 l, u ∈ disk → f u = u) : f l = l := by
  -- BEGIN PROOF
  have hcl : l ∈ closure disk := by
    rw [disk, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, hl]
  by_contra hne
  have hd : ContinuousAt (fun u : ℂ ↦ f u - u) l := hc.sub continuousAt_id
  have hne' : ∀ᶠ u in 𝓝 l, f u ≠ u :=
    (hd.eventually_ne (sub_ne_zero.mpr hne)).mono (fun _ hu ↦ sub_ne_zero.mp hu)
  obtain ⟨u, ⟨hEq, hNe⟩, hu⟩ := mem_closure_iff_nhds.mp hcl _ (he.and hne')
  exact hNe (hEq hu)
  -- END PROOF

end LeanLibrary.ClosedComponents
