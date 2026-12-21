module

public import LeanLibrary.ComplexDynamics.CriticalPetal.Defs

public section

namespace LeanLibrary.CriticalPetal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.SchlichtReciprocal

theorem output_expansion {z : ℂ} (hn : z ≠ 0) (hm : 1-z/2 ≠ 0) (hp : 1+z/2 ≠ 0) :
    (output z)⁻¹ = z⁻¹ + 5 + 49/4*z + remainder z := by
  -- BEGIN PROOF
  rw [output, remainder, residual, inv_div]
  generalize he : 1 - z / 2 = v at hm ⊢
  field_simp [hn, hm]
  rw [← he]
  ring
  -- END PROOF

end LeanLibrary.CriticalPetal
