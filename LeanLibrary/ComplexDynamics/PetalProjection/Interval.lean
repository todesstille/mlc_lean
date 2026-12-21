module

public import LeanLibrary.ComplexDynamics.PetalProjection.Defs

public section

namespace LeanLibrary.PetalProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation

theorem band_segment {W : ℝ} {w : ℂ} {m : ℕ} (hw : w ∈ band W) (hm : w + m ∈ band W)
    {j : ℕ} (hj : j ≤ m) : w + j ∈ band W := by
  -- BEGIN PROOF
  have hw' : 0 < w.re ∧ w.re < W := hw
  have hm' : 0 < w.re + (m : ℝ) ∧ w.re + (m : ℝ) < W := by
    simpa only [band, mem_setOf_eq, add_re, natCast_re] using hm
  have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
  have hj₀ : 0 ≤ (j : ℝ) := by positivity
  change 0 < (w + (j : ℂ)).re ∧ (w + (j : ℂ)).re < W
  rw [add_re, natCast_re]
  exact ⟨by linarith [hw'.1], by linarith [hm'.2]⟩
  -- END PROOF

end LeanLibrary.PetalProjection
