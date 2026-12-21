module

public import LeanLibrary.ComplexDynamics.CriticalPetal.Defs

public section

namespace LeanLibrary.CriticalPetal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.SchlichtReciprocal

theorem petal_preimage {φ : ℂ → ℂ} (hφ : IsNormalizer φ) {w z : ℂ}
    (hz : ‖z‖ ≤ 1/10) (he : normalized φ z = -w/2) :
    diskParam z ∈ domainV ∧ φ (diskParam z) = w := by
  -- BEGIN PROOF
  have hz' : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz.trans_lt (by norm_num))
  refine ⟨diskParam_geometry.2.2 hz', ?_⟩
  unfold normalized at he
  linear_combination (-2 : ℂ) * he
  -- END PROOF

end LeanLibrary.CriticalPetal
