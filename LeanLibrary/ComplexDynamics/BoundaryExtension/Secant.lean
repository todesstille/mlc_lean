module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem joint_secant (d : ℕ) :
    ∃ D : ℂ × ℂ × ℂ → ℂ, Continuous D ∧
      (∀ a x y, (quadraticMap a)^[d] x - (quadraticMap a)^[d] y =
        (x-y) * D (a,x,y)) ∧ ∀ a x, D (a,x,x) = value d (a,x) := by
  -- BEGIN PROOF
  induction d with
  | zero =>
    exact ⟨fun _ => 1, continuous_const, by simp, by simp [value]⟩
  | succ d ih =>
    obtain ⟨D, hD, hsec, hdiag⟩ := ih
    let F (v : ℂ × ℂ) := (quadraticMap v.1)^[d] v.2
    have hF : Continuous F := (joint_continuity d).1
    have hx : Continuous (fun w : ℂ × ℂ × ℂ => F (w.1, w.2.1)) :=
      hF.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have hy : Continuous (fun w : ℂ × ℂ × ℂ => F (w.1, w.2.2)) :=
      hF.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    refine ⟨fun w => D w * (F (w.1, w.2.1) + F (w.1, w.2.2)), hD.mul (hx.add hy), ?_, ?_⟩
    · intro a x y
      simp only [Function.iterate_succ_apply', quadraticMap_def]
      change F (a, x) ^ 2 + a - (F (a, y) ^ 2 + a) =
        (x - y) * (D (a, x, y) * (F (a, x) + F (a, y)))
      have hxy : F (a, x) - F (a, y) = (x - y) * D (a, x, y) := hsec a x y
      calc
        _ = (F (a, x) - F (a, y)) * (F (a, x) + F (a, y)) := by ring
        _ = _ := by rw [hxy, mul_assoc]
    · intro a x
      let g := (quadraticMap a)^[d]
      have hcomp : (quadraticMap a)^[d + 1] = quadraticMap a ∘ g :=
        funext (Function.iterate_succ_apply' (quadraticMap a) d)
      have hdg : Differentiable ℂ g := (differentiable_quadraticMap a).iterate d
      have hD' : D (a, x, x) = deriv g x := hdiag a x
      change D (a, x, x) * (g x + g x) = deriv ((quadraticMap a)^[d + 1]) x
      rw [hD', hcomp, deriv_comp x (differentiable_quadraticMap a).differentiableAt
        hdg.differentiableAt, deriv_quadraticMap]
      ring
  -- END PROOF

end LeanLibrary.BoundaryExtension
