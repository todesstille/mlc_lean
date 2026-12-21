module

public import LeanLibrary.ComplexDynamics.CriticalPetal.Factors
public import LeanLibrary.ComplexDynamics.CriticalPetal.Model
public import LeanLibrary.ComplexDynamics.CriticalPetal.Expansion
public import LeanLibrary.ComplexDynamics.CriticalPetal.Polynomial
public import LeanLibrary.ComplexDynamics.CriticalPetal.Error
public import LeanLibrary.ComplexDynamics.CriticalPetal.Direction
public import LeanLibrary.ComplexDynamics.CriticalPetal.Gain
public import LeanLibrary.ComplexDynamics.CriticalPetal.Radius
public import LeanLibrary.ComplexDynamics.CriticalPetal.Preimage
public import LeanLibrary.ComplexDynamics.CriticalPetal.Transfer
public import LeanLibrary.ComplexDynamics.CriticalPetal.Loss
public import LeanLibrary.ComplexDynamics.CriticalPetal.Disk

public section
noncomputable section

namespace LeanLibrary.CriticalPetal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.SchlichtReciprocal

variable {h φ : ℂ → ℂ} {w z : ℂ}

theorem output_gain (hn : z ≠ 0) (hz : ‖z‖ ≤ 1/10) (hr : 19/2 ≤ (z⁻¹).re) :
    (z⁻¹).re + 5 ≤ ((output z)⁻¹).re := by
  obtain ⟨hb,hm,hp⟩ := factor_control hz
  exact model_gain (output_expansion hn hm hp) (positive_direction hn hr)
    (remainder_bound hb (residual_bound hz))

/-- The height increases by at least one, in a disk independent of the normalizer. -/
theorem advance (hφ : IsNormalizer φ) (hf : EqOn (h ∘ φ) model domainV)
    (hw : w ∈ petal) : w ∈ φ '' domainV ∧ height w + 1 ≤ height (h w) := by
  change 27/2 ≤ height w at hw
  obtain ⟨hn,hs⟩ := height_radius (y := -w/2) (t := 27/2) (by norm_num) hw
  have hb : ‖-w/2‖ ≤ 2/27 := by linarith
  obtain ⟨z,hz,hb',he,hl⟩ := inverse_estimate (normal_schlicht hφ) hb hn
  obtain ⟨hm,hv⟩ := petal_preimage hφ hb' he
  refine ⟨⟨diskParam z,hm,hv⟩,?_⟩
  have hd : height w ≤ (z⁻¹).re + 4 := normalizer_loss hl
  have hu := output_gain hz hb' (by linarith)
  rw [transfer_height hf hm hv (model_output (factor_control hb').2.2)]
  linarith

theorem petal_invariant (hh : h ∈ analyticClass) : MapsTo h petal petal := by
  obtain ⟨φ,hφ,hf⟩ := hh
  intro w hw
  have ht := (advance hφ hf hw).2
  change 27/2 ≤ height w at hw
  change 27/2 ≤ height (h w)
  linarith

end LeanLibrary.CriticalPetal
