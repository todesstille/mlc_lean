module

public import LeanLibrary.ComplexDynamics.CriticalPetal.Defs

public section

namespace LeanLibrary.CriticalPetal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.SchlichtReciprocal

theorem normalizer_loss {y z : ℂ} (he : ‖y⁻¹ - z⁻¹‖ ≤ 4) :
    (y⁻¹).re ≤ (z⁻¹).re + 4 := by
  -- BEGIN PROOF
  have h := (Complex.re_le_norm (y⁻¹ - z⁻¹)).trans he
  rw [Complex.sub_re] at h
  linarith
  -- END PROOF

end LeanLibrary.CriticalPetal
