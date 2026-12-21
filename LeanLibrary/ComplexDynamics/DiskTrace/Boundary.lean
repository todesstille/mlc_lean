module

public import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
public import TauCeti.Analysis.Complex.Euclidean.Plane
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic

/-! Sobolev approximations from vanishing boundary data. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DiskTrace

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology
variable {Ω : Opens ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {x : ℂ} {r : ℝ}

/-- Approximation in the full W¹ᵖ norm, with both value and
gradient convergence available separately. -/
theorem approximate {u : W1p volume Ω p} (hu : u ∈ w1p0Submodule volume Ω p) :
    ∃ φ : ℕ → TestFunction Ω ℝ ⊤,
      let a := fun n => W1p.ofTestFunctionₗ volume Ω p (φ n)
      Tendsto a atTop (𝓝 u) ∧
      Tendsto (fun n => W1p.value (a n)) atTop (𝓝 (W1p.value u)) ∧
      Tendsto (fun n => W1p.gradient (a n)) atTop (𝓝 (W1p.gradient u)) := by
  change u ∈ (w1p0Submodule volume Ω p : Set (W1p volume Ω p)) at hu
  rw [coe_w1p0Submodule,mem_closure_iff_seq_limit] at hu
  obtain ⟨v,hv,ht⟩ := hu
  choose φ hφ using hv
  have he : (fun n => W1p.ofTestFunctionₗ volume Ω p (φ n)) = v := funext hφ
  rw [← he] at ht
  refine ⟨φ,ht,?_,?_⟩
  · simpa only [comp_def,W1p.valueL_apply] using (W1p.valueL.continuous.tendsto _).comp ht
  · simpa only [comp_def,W1p.gradientL_apply] using (W1p.gradientL.continuous.tendsto _).comp ht

/-- Equal continuous representatives on the frontier suffice, even
when the bounded domain has cusps or a nonrectifiable boundary. -/
theorem continuous_boundary (hp : p ≠ ∞) (hb : IsBounded (Ω : Set ℂ))
    {u v : W1p volume Ω p} {f g : ℂ → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set ℂ))) (hg : ContinuousOn g (closure (Ω : Set ℂ)))
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set ℂ)] f)
    (hv : W1p.value v =ᵐ[volume.restrict (Ω : Set ℂ)] g)
    (he : EqOn f g (frontier (Ω : Set ℂ))) :
    u - v ∈ w1p0Submodule volume Ω p := by
  apply W1p.mem_w1p0Submodule_of_continuousOn_closure hp hb (hf.sub hg)
    (fun z hz => sub_eq_zero.mpr (he hz))
  exact (W1p.value_sub_ae u v).trans (hu.sub hv)

end LeanLibrary.DiskTrace
