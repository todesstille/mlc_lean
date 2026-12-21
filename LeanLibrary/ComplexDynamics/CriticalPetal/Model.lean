module

public import LeanLibrary.ComplexDynamics.CriticalPetal.Defs

public section

namespace LeanLibrary.CriticalPetal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.SchlichtReciprocal

theorem model_output {z : ℂ} (hp : 1+z/2 ≠ 0) :
    -model (diskParam z) / 2 = output z := by
  -- BEGIN PROOF
  have hden := pow_ne_zero 2 hp
  have he : 1 + diskParam z = (1 - z / 2) ^ 2 / (1 + z / 2) ^ 2 := by
    rw [diskParam, eq_div_iff hden, add_mul, one_mul, div_mul_cancel₀ _ hden]
    ring
  rw [model, he, diskParam, output]
  generalize 1 + z / 2 = a at hp ⊢
  field_simp [hp]
  -- END PROOF

end LeanLibrary.CriticalPetal
