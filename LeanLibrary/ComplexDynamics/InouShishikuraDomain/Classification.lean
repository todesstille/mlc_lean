module

public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Defs

public section

namespace LeanLibrary.InouShishikuraDomain

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem critical_iff {w z : ℂ} {φ h : ℂ → ℂ} (hφ : IsNormalizer φ) (hz : z ∈ domainV)
    (hw : φ z = w) (hs : sourcePoint ∈ domainV) (hm : (-1 : ℂ) ∉ domainV)
    (hd : deriv h w * deriv φ z = (1+z)*(1+3*z)) (hn : deriv φ z ≠ 0) :
    deriv h w = 0 ↔ w = criticalPoint φ := by
  -- BEGIN PROOF
  constructor
  · intro hh
    have hprod : (1+z)*(1+3*z) = 0 := hd.symm.trans (by rw [hh, zero_mul])
    rcases mul_eq_zero.mp hprod with h₁ | h₂
    · have hneg : z = -1 := by linear_combination h₁
      exact (hm (hneg ▸ hz)).elim
    · have hsrc : z = sourcePoint := by
        rw [sourcePoint]
        linear_combination (1/3 : ℂ) * h₂
      rw [criticalPoint, ← hw, hsrc]
  · intro hh
    have hsrc : z = sourcePoint := hφ.injOn hz hs (hw.trans hh)
    have hzero : (1+z)*(1+3*z) = 0 := by rw [hsrc, sourcePoint]; norm_num
    exact (mul_eq_zero.mp (hd.trans hzero)).resolve_right hn
  -- END PROOF

end LeanLibrary.InouShishikuraDomain
