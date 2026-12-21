module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem orbit_velocity {c a : ℂ} {p : ℕ} {x : ℂ → ℂ}
    (hx : Satellite.Parent (family c p) a x) :
    ∃ v : ℕ → ℂ, v p = v 0 ∧
      (∀ i : ℕ, HasDerivAt (fun t => family c i t (x t)) (v i) 0) ∧
      ∀ i : ℕ, v (i+1) = 2 * (quadraticMap c)^[i] a * v i + 1 := by
  -- BEGIN PROOF
  let y (i : ℕ) (t : ℂ) := family c i t (x t)
  have hnext (i : ℕ) : y (i + 1) = fun t => y i t ^ 2 + (c + t) := by
    funext t
    simp only [y, family, iterate_succ_apply', quadraticMap_def]
  have hparam := (hasDerivAt_id' (0 : ℂ)).const_add c
  have hd (i : ℕ) : DifferentiableAt ℂ (y i) 0 := by
    induction i with
    | zero => exact hx.analytic.differentiableAt
    | succ i ih =>
      rw [hnext]
      exact (ih.pow 2).add hparam.differentiableAt
  have hvalue (i : ℕ) : y i 0 = (quadraticMap c)^[i] a := by
    simp only [y, family, add_zero, hx.value]
  refine ⟨fun i => deriv (y i) 0, ?_, fun i => (hd i).hasDerivAt, ?_⟩
  · have hfixed : y p =ᶠ[𝓝 0] y 0 := hx.fixed
    exact hfixed.deriv_eq
  · intro i
    change deriv (y (i + 1)) 0 = 2 * (quadraticMap c)^[i] a * deriv (y i) 0 + 1
    rw [hnext]
    simpa [hvalue] using (((hd i).hasDerivAt.fun_pow 2).fun_add hparam).deriv
  -- END PROOF

end LeanLibrary.MultiplierRegularity
