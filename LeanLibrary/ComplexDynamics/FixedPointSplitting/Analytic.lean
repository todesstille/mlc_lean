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

theorem sigma_germ {h : ℂ → ℂ} {l : ℂ} (hs : SourceData h l) (hn : l ≠ 0) :
    AnalyticAt ℂ (sigma h) l ∧ l * sigma h l = source h l := by
  -- BEGIN PROOF
  exact ⟨hs.analytic.fun_div analyticAt_id hn, mul_div_cancel₀ _ hn⟩
  -- END PROOF

end LeanLibrary.FixedPointSplitting
