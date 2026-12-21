module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem multiplier_variation {c a : ℂ} {p : ℕ} {x : ℂ → ℂ} {v : ℕ → ℂ}
    (hx : x 0 = a)
    (hne : ∀ i < p, (quadraticMap c)^[i] a ≠ 0)
    (hv : ∀ i : ℕ, HasDerivAt (fun t => family c i t (x t)) (v i) 0) :
    HasDerivAt (multiplier c p x)
      (deriv ((quadraticMap c)^[p]) a *
        ∑ i ∈ Finset.range p, v i / (quadraticMap c)^[i] a) 0 := by
  -- BEGIN PROOF
  have hstep (i : ℕ) : multiplier c (i + 1) x =
      (fun t => 2 * family c i t (x t) * multiplier c i x t) := by
    funext t
    let g := quadraticMap (c + t)
    have hg : HasDerivAt (g^[i]) (multiplier c i x t) (x t) :=
      ((differentiable_quadraticMap (c + t)).iterate i (x t)).hasDerivAt
    have hcomp := (hasDerivAt_quadraticMap (c + t) (g^[i] (x t))).comp (x t) hg
    change deriv (g^[i + 1]) (x t) = 2 * g^[i] (x t) * multiplier c i x t
    have heq : g^[i + 1] = g ∘ (g^[i]) := funext (Function.iterate_succ_apply' g i)
    rw [heq]
    exact hcomp.deriv
  have hzero (i : ℕ) : family c i 0 (x 0) = (quadraticMap c)^[i] a := by
    rw [family, add_zero, hx]
  have hmain (n : ℕ) (hn : n ≤ p) : HasDerivAt (multiplier c n x)
      (multiplier c n x 0 * ∑ i ∈ Finset.range n, v i / (quadraticMap c)^[i] a) 0 := by
    induction n with
    | zero =>
      have hconst : multiplier c 0 x = (fun _ => 1) := by
        funext t
        rw [multiplier, family, Function.iterate_zero, deriv_id]
      rw [hconst, Finset.sum_range_zero, mul_zero]
      exact hasDerivAt_const _ _
    | succ i ih =>
      have hd := ((hv i).const_mul 2).fun_mul (ih (Nat.le_of_succ_le hn))
      rw [← hstep i] at hd
      apply hd.congr_deriv
      simp only [hstep i, Finset.sum_range_succ, hzero]
      field_simp [hne i (Nat.lt_of_succ_le hn)]
      ring
  have hp0 : multiplier c p x 0 = deriv ((quadraticMap c)^[p]) a := by
    rw [multiplier, family, add_zero, hx]
  rw [← hp0]
  exact hmain p le_rfl
  -- END PROOF

end LeanLibrary.MultiplierRegularity
