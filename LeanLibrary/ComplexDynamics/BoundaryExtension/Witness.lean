module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem meets_region {p : ℕ} {b c z l : ℂ} {F : ℂ → ℂ} (h : Landing p b c z l)
    (hf : Branch p c z l F) (V : Set ℂ) (hv : V ∈ 𝓝 l) :
    ∃ u ∈ V ∩ disk, F u ∈ region p b := by
  -- BEGIN PROOF
  have hv' : V ∈ 𝓝 (value p (c, z)) := by rwa [h.mult]
  have hnear : ∀ᶠ w in 𝓝 ((c, z) : ℂ × ℂ), value p w ∈ V :=
    (joint_continuity p).2.continuousAt.preimage_mem_nhds hv'
  obtain ⟨w, hw, hsheet⟩ := mem_closure_iff_nhds.mp h.mark _ (hnear.and hf.captures)
  have hc : c ∉ locus p := (boundary_outside (locus_open p) h.edge).2
  have hne : w.1 ≠ c := fun he =>
    hc (he ▸ connectedComponentIn_subset (locus p) b hsheet.1)
  have heq := hw.2 hne hsheet.2.1
  exact ⟨value p w, ⟨hw.1, hsheet.2.2⟩, by rw [heq]; exact hsheet.1⟩
  -- END PROOF

end LeanLibrary.BoundaryExtension
