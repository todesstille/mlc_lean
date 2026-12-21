module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem transfer_branch {p : ℕ} {c z l : ℂ} {F G : ℂ → ℂ} (hv : value p (c,z) = l)
    (hf : Branch p c z l F) (he : F =ᶠ[𝓝 l] G) : Branch p c z l G := by
  -- BEGIN PROOF
  refine ⟨hf.analytic.congr he, he.eq_of_nhds.symm.trans hf.base, ?_, ?_⟩
  · filter_upwards [hf.realizes, he] with u hu heu
    rwa [heu] at hu
  · have htend : Tendsto (value p) (𝓝 (c,z)) (𝓝 l) := by
      simpa only [hv] using ((joint_continuity p).2.continuousAt (x := (c,z))).tendsto
    filter_upwards [hf.captures, htend.eventually he] with w hw hew
    intro hne hper
    exact hew.symm.trans (hw hne hper)
  -- END PROOF

end LeanLibrary.BoundaryExtension
