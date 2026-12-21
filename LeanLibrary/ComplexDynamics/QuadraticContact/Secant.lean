module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Defs

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem quadratic_secant (c : ℂ) (p : ℕ) :
    ∃ D : ℂ → ℂ → ℂ, Continuous (uncurry D) ∧
      (∀ x y, (quadraticMap c)^[p] x - (quadraticMap c)^[p] y = (x - y) * D x y) ∧
      ∀ x, D x x = deriv ((quadraticMap c)^[p]) x := by
  -- BEGIN PROOF
  induction p with
  | zero =>
    exact ⟨fun _ _ ↦ 1, continuous_const, by simp, by simp⟩
  | succ p ih =>
    obtain ⟨D, hD, hsec, hdiag⟩ := ih
    let g := (quadraticMap c)^[p]
    have hdg : Differentiable ℂ g := (differentiable_quadraticMap c).iterate p
    have hg : Continuous g := hdg.continuous
    refine ⟨fun x y ↦ D x y * (g x + g y), ?_, ?_, ?_⟩
    · exact hD.mul ((hg.comp continuous_fst).add (hg.comp continuous_snd))
    · intro x y
      simp only [Function.iterate_succ_apply', quadraticMap_def]
      change g x ^ 2 + c - (g y ^ 2 + c) = (x - y) * (D x y * (g x + g y))
      calc
        _ = (g x - g y) * (g x + g y) := by ring
        _ = _ := by rw [hsec x y, mul_assoc]
    · intro x
      have hcomp : (quadraticMap c)^[p + 1] = quadraticMap c ∘ g :=
        funext (Function.iterate_succ_apply' (quadraticMap c) p)
      change D x x * (g x + g x) = deriv ((quadraticMap c)^[p + 1]) x
      rw [hdiag, hcomp, deriv_comp x (differentiable_quadraticMap c).differentiableAt
        hdg.differentiableAt, deriv_quadraticMap]
      ring
  -- END PROOF

end LeanLibrary.QuadraticContact
