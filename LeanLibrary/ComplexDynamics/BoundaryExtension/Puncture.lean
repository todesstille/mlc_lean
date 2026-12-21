module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem to_increment {c z : ℂ} {P : ℂ → Prop} (hp : ∀ᶠ t in 𝓝[≠] (0 : ℂ), P t) :
    ∀ᶠ w in 𝓝 ((c,z) : ℂ × ℂ), w.1 ≠ c → P (w.1 - c) := by
  -- BEGIN PROOF
  have hcont : Continuous (fun w : ℂ × ℂ => w.1 - c) :=
    continuous_fst.sub continuous_const
  have htend : Tendsto (fun w : ℂ × ℂ => w.1 - c) (𝓝 (c, z)) (𝓝 0) := by
    simpa only [sub_self] using hcont.tendsto (c, z)
  exact (htend.eventually (eventually_nhdsWithin_iff.mp hp)).mono
    fun w hw hne => hw (sub_ne_zero.mpr hne)
  -- END PROOF

end LeanLibrary.BoundaryExtension
