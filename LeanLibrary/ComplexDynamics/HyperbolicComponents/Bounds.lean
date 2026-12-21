module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem marked_bounds {p : ℕ} {c z : ℂ} (h : Attracts p c z)
    (hm : c ∈ mandelbrotSet) :
    ‖c‖ ≤ 2 ∧ ‖z‖ ≤ 2 := by
  -- BEGIN PROOF
  have hc := norm_le_two_of_mem_mandelbrotSet hm
  have hfixed : IsFixedPt ((quadraticMap c)^[p]) z := by
    rw [← h.period]
    exact iterate_minimalPeriod
  have hlim (w : ℂ) (hw : w ∈ ({z} : Set ℂ)) :
      Tendsto (fun n : ℕ ↦ (quadraticMap c)^[p * n] w) atTop (𝓝 z) := by
    have hwz := Set.mem_singleton_iff.mp hw
    subst w
    have hconst : (fun n : ℕ ↦ (quadraticMap c)^[p * n] z) = fun _ ↦ z := by
      funext n
      rw [Function.iterate_mul]
      exact (hfixed.iterate n).eq
    rw [hconst]
    exact tendsto_const_nhds
  have hz : z ∈ visits (quadraticMap c) ({z} : Set ℂ) :=
    ⟨0, by simp⟩
  exact ⟨hc, (max_eq_right hc) ▸ visits_bounded h.pos hlim z hz⟩
  -- END PROOF

end LeanLibrary.HyperbolicComponents
