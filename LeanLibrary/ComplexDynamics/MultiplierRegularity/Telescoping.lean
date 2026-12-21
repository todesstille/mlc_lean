module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem adjoint_sum {p : ℕ} {z u v : ℕ → ℂ}
    (hz : ∀ i < p, z i ≠ 0) (hu : Adj p z u) (hv : v p = v 0)
    (hstep : ∀ i : ℕ, v (i+1) = 2 * z i * v i + 1) :
    ∑ i ∈ Finset.range p, u (i+1) = ∑ i ∈ Finset.range p, v i / z i := by
  -- BEGIN PROOF
  have hterm (i : ℕ) (hi : i < p) :
      u (i + 1) = v i / z i + (v (i + 1) * u (i + 1) - v i * u i) := by
    rw [hstep i, hu.2 i hi]
    field_simp [hz i hi]
    ring
  calc
    ∑ i ∈ Finset.range p, u (i + 1) =
        ∑ i ∈ Finset.range p, (v i / z i + (v (i + 1) * u (i + 1) - v i * u i)) :=
      Finset.sum_congr rfl fun i hi => hterm i (Finset.mem_range.mp hi)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun i => v i * u i) p,
        hv, hu.1, sub_self, add_zero]
  -- END PROOF

end LeanLibrary.MultiplierRegularity
