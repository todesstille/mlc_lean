module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem graph_value {S : Set ℂ} {f : ℂ → ℂ} {c l : ℂ}
    (hf : ContinuousAt f c)
    (h : (c,l) ∈ closure ((fun x => (x,f x)) '' S)) : f c = l := by
  -- BEGIN PROOF
  by_contra hne
  have hc : ContinuousAt (fun w : ℂ × ℂ ↦ f w.1 - w.2) (c,l) :=
    (hf.comp continuous_fst.continuousAt).sub continuous_snd.continuousAt
  have he : ∀ᶠ w : ℂ × ℂ in 𝓝 (c,l), f w.1 - w.2 ≠ 0 :=
    hc.eventually_ne (sub_ne_zero.mpr hne)
  obtain ⟨_, hw, x, _, rfl⟩ := mem_closure_iff_nhds.mp h _ he
  exact hw (sub_self (f x))
  -- END PROOF

end LeanLibrary.BoundaryExtension
