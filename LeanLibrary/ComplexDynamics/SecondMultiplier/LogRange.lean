module

public import LeanLibrary.ComplexDynamics.SecondMultiplier.Defs

public section

namespace LeanLibrary.SecondMultiplier

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting

theorem log_disk {l m : ℂ} (hl : l ∈ window) (hm : ‖m-1‖ ≤ 24 * ‖l-1‖) :
    ‖m-1‖ < 1/2 ∧ m ∈ Complex.slitPlane := by
  -- BEGIN PROOF
  have hl' := (window_bounds hl).2.2.2
  norm_num [radius] at hl'
  have hm' : ‖m-1‖ < 1/2 := by linarith
  have hre := Complex.re_le_norm (1-m)
  rw [norm_sub_rev (1 : ℂ) m, Complex.sub_re, Complex.one_re] at hre
  exact ⟨hm', Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))⟩
  -- END PROOF

end LeanLibrary.SecondMultiplier
