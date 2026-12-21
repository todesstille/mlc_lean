module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem cycle_data {c a : ℂ} {p : ℕ} (hp : 0 < p)
    (hper : minimalPeriod (quadraticMap c) a = p)
    (hd : deriv ((quadraticMap c)^[p]) a ≠ 0) :
    Cycle c p (fun i => (quadraticMap c)^[i] a)
      (fun i => deriv ((quadraticMap c)^[i]) a) := by
  -- BEGIN PROOF
  let g := quadraticMap c
  let z (i : ℕ) := g^[i] a
  let d (i : ℕ) := deriv (g^[i]) a
  change Cycle c p z d
  have hstep (i : ℕ) : z (i + 1) = g (z i) := Function.iterate_succ_apply' g i a
  have hchain (i : ℕ) : d (i + 1) = 2 * z i * d i := by
    have heq : g^[i + 1] = g ∘ (g^[i]) := funext (Function.iterate_succ_apply' g i)
    change deriv (g^[i + 1]) a = 2 * z i * d i
    rw [heq]
    exact ((hasDerivAt_quadraticMap c (z i)).comp a
      ((differentiable_quadraticMap c).iterate i a).hasDerivAt).deriv
  have hregular (i : ℕ) (hi : i ≤ p) : d i ≠ 0 := by
    intro hz
    have hprop (j : ℕ) (hij : i ≤ j) : d j = 0 := by
      induction j, hij using Nat.le_induction with
      | base => exact hz
      | succ j _ ih => rw [hchain, ih, mul_zero]
    exact hd (hprop p hi)
  have hstart : z 0 = a := Function.iterate_zero_apply g a
  refine ⟨hp, fun i _ => hstep i, ?_, ?_, ?_, fun i _ => hchain i, hregular, ?_⟩
  · rw [hstart, ← hper]
    exact Function.iterate_minimalPeriod
  · intro i hi hzi
    by_contra hine
    have hret : IsPeriodicPt g i a := hzi.trans hstart
    have hle := hret.minimalPeriod_le (Nat.pos_of_ne_zero hine)
    exact hi.not_ge (hper ▸ hle)
  · change deriv (g^[0]) a = 1
    rw [Function.iterate_zero, deriv_id]
  · intro i hi hz
    apply hregular (i + 1) (Nat.succ_le_of_lt hi)
    rw [hchain, hz, mul_zero, zero_mul]
  -- END PROOF

end LeanLibrary.MultiplierRegularity
