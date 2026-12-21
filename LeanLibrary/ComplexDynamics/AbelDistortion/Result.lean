module

public import LeanLibrary.ComplexDynamics.AbelDistortion.Step
public import LeanLibrary.ComplexDynamics.AbelDistortion.Regular
public import LeanLibrary.ComplexDynamics.AbelDistortion.Geometry
public import LeanLibrary.ComplexDynamics.AbelDistortion.Normalize
public import LeanLibrary.ComplexDynamics.AbelDistortion.Ratio
public import LeanLibrary.ComplexDynamics.AbelDistortion.Scale
public import LeanLibrary.ComplexDynamics.AbelDistortion.Distortion
public import LeanLibrary.ComplexDynamics.AbelDistortion.Sandwich
public import LeanLibrary.ComplexDynamics.AbelDistortion.Reciprocal
public import LeanLibrary.ComplexDynamics.AbelDistortion.Translation

public section
noncomputable section

namespace LeanLibrary.AbelDistortion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

variable {ψ : ℂ → ℂ} {w d : ℂ} {R : ℝ}

theorem scaled_data (h : AbelDisk ψ w d R) :
    IsSchlicht (rescale ψ w R) ∧ d / (R : ℂ) ≠ 0 ∧
      ratio (rescale ψ w R) (d / (R : ℂ)) = d * deriv ψ w := by
  obtain ⟨hr,hd⟩ := abel_regular h
  obtain ⟨hm,hi⟩ := rescale_maps (w := w) hr
  have hf := rescale_schlicht h hr hd hm hi
  have hn := div_ne_zero (step_norm h.step).2.2 (Complex.ofReal_ne_zero.mpr hr.ne')
  exact ⟨hf,hn,(ratio_formula hf hn).trans (abel_ratio h hr hd)⟩

theorem interior_distortion (h : AbelDisk ψ w d R) :
    1/50 ≤ ‖deriv ψ w‖ ∧ ‖deriv ψ w‖ ≤ 6 := by
  obtain ⟨hf,hn,_⟩ := scaled_data h
  obtain ⟨hl,hu,_⟩ := step_norm h.step
  obtain ⟨hr,hd⟩ := abel_regular h
  have he := koebe_ratio hf hn (scaled_step h.size hu).1
  rw [abel_ratio h hr hd] at he
  exact deriv_window hl hu he

theorem large_disk_error (h : AbelDisk ψ w d R) (hr : 13 ≤ R) :
    ‖deriv ψ w - 1‖ ≤ 4/R + 2 * ‖d-1‖ := by
  obtain ⟨hf,_,he⟩ := scaled_data h
  obtain ⟨hl,hu,hn⟩ := step_norm h.step
  have hb := ratio_estimate hf ((scaled_step h.size hu).2 hr)
  rw [he] at hb
  exact unit_error hl (reciprocal_scale (abel_regular h).1 hn hb)

end LeanLibrary.AbelDistortion
