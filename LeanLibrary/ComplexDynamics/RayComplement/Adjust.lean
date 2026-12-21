module

public import LeanLibrary.ComplexDynamics.RayComplement.Defs

public section

namespace LeanLibrary.RayComplement

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift

theorem adjust_path {A B L : unitInterval → ℂ} (ha : PathLog A L) (hc : Continuous B)
    (h0 : B 0 = 1) (hn : ∀ s, A s ≠ 0) (hp : ∀ s, 0 < (B s / A s).re) :
    (∀ s, B s ≠ 0) ∧ pathBranch B 1 = L 1 + Complex.log (B 1 / A 1) := by
  -- BEGIN PROOF
  have hb : ∀ s, B s ≠ 0 := by
    intro s hz
    have hs := hp s
    simp [hz] at hs
  have hA : Continuous A := by
    rw [show A = Complex.exp ∘ L from funext (fun s => (ha.identity s).symm)]
    exact Complex.continuous_exp.comp ha.continuous
  have hA0 : A 0 = 1 := by
    simpa only [ha.initial, Complex.exp_zero] using (ha.identity 0).symm
  have hlog : PathLog B (fun s => L s + Complex.log (B s / A s)) := by
    refine ⟨ha.continuous.add ((hc.div hA hn).clog (fun s => Or.inl (hp s))), ?_, ?_⟩
    · simp [ha.initial, h0, hA0]
    · intro s
      rw [Complex.exp_add, ha.identity s, Complex.exp_log (div_ne_zero (hb s) (hn s)),
        mul_div_cancel₀ _ (hn s)]
  exact ⟨hb, congrFun (path_branch_eq hlog) 1⟩
  -- END PROOF

end LeanLibrary.RayComplement
