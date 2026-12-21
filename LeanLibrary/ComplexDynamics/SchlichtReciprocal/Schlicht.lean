module

public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Defs

public section

namespace LeanLibrary.SchlichtReciprocal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem normal_schlicht {φ : ℂ → ℂ} (h : IsNormalizer φ) : IsSchlicht (normalized φ) := by
  -- BEGIN PROOF
  obtain ⟨hd, hi, hm⟩ := diskParam_geometry
  obtain ⟨hz, hdz, _, _, _⟩ := diskParam_jets
  refine Complex.isSchlicht_iff.mpr ⟨(h.differentiableOn.comp hd hm).const_mul (-1 / 2), ?_, ?_, ?_⟩
  · intro z hz' w hw' he
    exact hi hz' hw' (h.injOn (hm hz') (hm hw')
      (mul_left_cancel₀ (by norm_num : (-1 / 2 : ℂ) ≠ 0) he))
  · simp [normalized, hz, h.map_zero]
  · have hφ : HasDerivAt φ 1 (diskParam 0) := by
      rw [hz]
      have hne : deriv φ 0 ≠ 0 := h.deriv_zero.trans_ne one_ne_zero
      exact (differentiableAt_of_deriv_ne_zero hne).hasDerivAt.congr_deriv h.deriv_zero
    have hpar : HasDerivAt diskParam (-2) 0 :=
      (hd.differentiableAt (ball_mem_nhds _ zero_lt_one)).hasDerivAt.congr_deriv hdz
    change deriv (fun z ↦ (-1 / 2 : ℂ) * (φ ∘ diskParam) z) 0 = 1
    rw [deriv_const_mul_field, (hφ.comp 0 hpar).deriv]
    norm_num
  -- END PROOF

end LeanLibrary.SchlichtReciprocal
