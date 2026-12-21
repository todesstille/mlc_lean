module

public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Schlicht
public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Slope
public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Removal
public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Formula
public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Growth
public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Denominator
public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Automorphism
public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Transform
public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Schwarz
public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Recover
public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Difference
public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Radius

public section
noncomputable section

namespace LeanLibrary.SchlichtReciprocal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

variable {f φ : ℂ → ℂ} {z y : ℂ}

theorem ratio_estimate (hf : IsSchlicht f) (hz : ‖z‖ ≤ 1/10) :
    ‖ratio f z - 1‖ ≤ 4 * ‖z‖ := by
  obtain ⟨hd,h0⟩ := ratio_holomorphic hf (fun _ hw => slope_nonzero hf hw)
  have bound : ∀ w ∈ ball (0 : ℂ) (1/2), ‖ratio f w‖ ≤ 9/4 :=
    fun _ hw => half_bound hf hw h0 (fun h => ratio_formula hf h)
  obtain ⟨hg,hg0,hm⟩ := centered_map (hd.mono (ball_subset_ball (by norm_num))) h0
    (fun w hw => ⟨centered_denom (bound w hw), centered_bound (bound w hw)⟩)
  have hz' : z ∈ ball (0 : ℂ) (1/2) := mem_ball_zero_iff.mpr (by linarith)
  exact undo_centering (norm_nonneg _) hz (centered_denom (bound z hz'))
    (schwarz_estimate hg hg0 hm hz)

theorem reciprocal_estimate (hf : IsSchlicht f) (hn : z ≠ 0) (hz : ‖z‖ ≤ 1/10) :
    ‖(f z)⁻¹ - z⁻¹‖ ≤ 4 := by
  have he := ratio_estimate hf hz
  rw [ratio_formula hf hn] at he
  exact reciprocal_difference hn he

theorem inverse_estimate (hf : IsSchlicht f) (hy : ‖y‖ ≤ 2/27) (hn : y ≠ 0) :
    ∃ z, z ≠ 0 ∧ ‖z‖ ≤ 1/10 ∧ f z = y ∧ ‖y⁻¹ - z⁻¹‖ ≤ 4 := by
  obtain ⟨z,hz,rfl⟩ := small_preimage hf hy
  have hn' : z ≠ 0 := fun h => hn ((congrArg f h).trans hf.map_zero)
  exact ⟨z,hn',hz,rfl,reciprocal_estimate hf hn' hz⟩

end LeanLibrary.SchlichtReciprocal
