module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Defs

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem quadratic_iterate_not_id (c a : ℂ) {m : ℕ} (hm : 0 < m) :
    ¬ ((quadraticMap c)^[m] =ᶠ[𝓝 a] id) := by
  -- BEGIN PROOF
  intro heq
  have han : AnalyticOnNhd ℂ ((quadraticMap c)^[m]) univ :=
    fun z _ => ((differentiable_quadraticMap c).iterate m).analyticAt z
  have hid : AnalyticOnNhd ℂ (id : ℂ → ℂ) univ := fun _ _ => analyticAt_id
  have hall := han.eqOn_of_preconnected_of_eventuallyEq hid isPreconnected_univ (mem_univ a) heq
  have hpos : (quadraticMap c)^[m] 1 = (1 : ℂ) := hall (mem_univ _)
  have hneg : (quadraticMap c)^[m] (-1) = (-1 : ℂ) := hall (mem_univ _)
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  have hfirst : quadraticMap c 1 = quadraticMap c (-1) := by
    norm_num [quadraticMap_def]
  have hsame : (quadraticMap c)^[k + 1] 1 = (quadraticMap c)^[k + 1] (-1) := by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hfirst]
  rw [hpos, hneg] at hsame
  norm_num at hsame
  -- END PROOF

end LeanLibrary.QuadraticContact
