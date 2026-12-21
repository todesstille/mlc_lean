module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem make_marking {c a : ℂ} {p : ℕ} (hp : 0 < p)
    (hper : minimalPeriod (quadraticMap c) a = p)
    (h : a = 0 ∨ deriv ((quadraticMap c)^[p]) a = 1) :
    Marking c p (fun i => (quadraticMap c)^[i] a) := by
  -- BEGIN PROOF
  let z (i : ℕ) := (quadraticMap c)^[i] a
  change Marking c p z
  have hstart : z 0 = a := Function.iterate_zero_apply (quadraticMap c) a
  have hfirst (i : ℕ) (hi : i < p) (hzi : z i = z 0) : i = 0 := by
    by_contra hine
    have hret : IsPeriodicPt (quadraticMap c) i a := hzi.trans hstart
    have hle := hret.minimalPeriod_le (Nat.pos_of_ne_zero hine)
    exact hi.not_ge (hper ▸ hle)
  have hclose : z p = z 0 := by
    rw [hstart]
    change (quadraticMap c)^[p] a = a
    rw [← hper]
    exact Function.iterate_minimalPeriod
  have hproduct (hd : deriv ((quadraticMap c)^[p]) a = 1) :
      (∏ j ∈ Finset.range p, 2 * z j) = 1 := by
    rw [Dynamics.deriv_iterate_eq_prod (fun _ _ => differentiableAt_quadraticMap c _)] at hd
    simpa only [deriv_quadraticMap, z] using hd
  refine ⟨hp, fun i _ => Function.iterate_succ_apply' (quadraticMap c) i a,
    hclose, hfirst, ?_, ?_⟩
  · intro i hi hine
    rcases h with ha | hd
    · intro hz
      exact hine (hfirst i hi (hz.trans (hstart.trans ha).symm))
    · have hprod : (∏ j ∈ Finset.range p, 2 * z j) ≠ 0 := by
        rw [hproduct hd]
        exact one_ne_zero
      have hnonzero := Finset.prod_ne_zero_iff.mp hprod
      exact (mul_ne_zero_iff.mp (hnonzero i (Finset.mem_range.mpr hi))).2
  · rcases h with ha | hd
    · exact Or.inl (hstart.trans ha)
    · exact Or.inr (hproduct hd)
  -- END PROOF

end LeanLibrary.PrimitiveParameter
