module

public import LeanLibrary.ComplexDynamics.HighPotential.Defs

public section

namespace LeanLibrary.HighPotential

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability
open LeanLibrary.HighSeriesLimit
open LeanLibrary.ScaledIteration

theorem bounded_expansion {x y C : ℝ} (he : ∀ᶠ n : ℕ in atTop, (2:ℝ)^n * |x-y| ≤ C) : x = y := by
  -- BEGIN PROOF
  by_contra hn
  have ha : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hn)
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨n, hb, hs⟩ := (he.and (ht.eventually_gt_atTop (C / |x - y|))).exists
  exact ((div_lt_iff₀ ha).mp hs).not_ge hb
  -- END PROOF

end LeanLibrary.HighPotential
