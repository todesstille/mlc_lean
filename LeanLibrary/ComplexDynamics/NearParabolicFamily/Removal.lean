module

public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Defs

public section

namespace LeanLibrary.NearParabolicFamily

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

theorem slope_analytic {h : ℂ → ℂ} (b : BaseData h) :
    AnalyticOnNhd ℂ (slopeMap h) (ball 0 (1/2)) ∧ slopeMap h 0 = 1 := by
  -- BEGIN PROOF
  have hball : ball (0 : ℂ) (1 / 2) ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (by norm_num)
  refine ⟨(Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).mpr
    ((Complex.differentiableOn_dslope hball).mpr b.analytic.differentiableOn), ?_⟩
  rw [slopeMap, dslope_same, b.tangent]
  -- END PROOF

end LeanLibrary.NearParabolicFamily
