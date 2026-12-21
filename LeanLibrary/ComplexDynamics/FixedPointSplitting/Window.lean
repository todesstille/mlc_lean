module

public import LeanLibrary.ComplexDynamics.FixedPointSplitting.Defs

public section

namespace LeanLibrary.FixedPointSplitting

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse

theorem window_bounds {l : ℂ} (hl : l ∈ window) :
    l ≠ 0 ∧ 1/2 ≤ ‖l‖ ∧ ‖l‖ ≤ 2 ∧ ‖l-1‖ < radius/32 := by
  -- BEGIN PROOF
  have hb : ‖l - 1‖ < radius/32 := by
    simpa only [window, mem_ball, dist_eq_norm] using hl
  have hh := hb
  norm_num [radius] at hh
  have hup := norm_sub_norm_le l (1 : ℂ)
  have hlo := norm_sub_norm_le (1 : ℂ) l
  rw [norm_sub_rev (1 : ℂ) l] at hlo
  rw [norm_one] at hup hlo
  have hpos : 1/2 ≤ ‖l‖ := by linarith
  refine ⟨?_, hpos, by linarith, hb⟩
  intro he
  rw [he, norm_zero] at hpos
  norm_num at hpos
  -- END PROOF

end LeanLibrary.FixedPointSplitting
