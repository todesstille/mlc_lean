module

public import LeanLibrary.ComplexDynamics.AbelDistortion.Defs

public section

namespace LeanLibrary.AbelDistortion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

theorem abel_ratio {ψ : ℂ → ℂ} {w d : ℂ} {R : ℝ} (h : AbelDisk ψ w d R)
    (hr : 0 < R) (hd : deriv ψ w ≠ 0) :
    (d / (R:ℂ)) / rescale ψ w R (d / (R:ℂ)) = d * deriv ψ w := by
  -- BEGIN PROOF
  have hr₀ : (R : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have he : (R : ℂ) * (d / R) = d := by field_simp
  rw [rescale, he, h.abel, add_sub_cancel_left]
  field_simp [hr₀, hd]
  -- END PROOF

end LeanLibrary.AbelDistortion
