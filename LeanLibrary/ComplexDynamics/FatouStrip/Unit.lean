module

public import LeanLibrary.ComplexDynamics.FatouStrip.Defs

public section

namespace LeanLibrary.FatouStrip

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain

theorem band_one {w : ℂ} {W : ℝ} :
    w ∈ band (W-1) ↔ w ∈ band W ∧ w+1 ∈ band W := by
  -- BEGIN PROOF
  simp only [band, mem_setOf_eq, Complex.add_re, Complex.one_re]
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨⟨hl, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨hl, _⟩, _, hu⟩
    exact ⟨hl, by linarith⟩
  -- END PROOF

end LeanLibrary.FatouStrip
