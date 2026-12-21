module

public import LeanLibrary.ComplexDynamics.ScaledIteration.Defs

public section

namespace LeanLibrary.ScaledIteration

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

theorem high_analytic {c : ℂ} {g : ℂ → ℂ} (hg : HighSeries c g) :
    AnalyticOnNhd ℂ (highPoint c g) puncturedBall := by
  -- BEGIN PROOF
  intro z hz
  have hn : z ≠ 0 := Set.mem_singleton_iff.not.mp hz.2
  have hr : (basinRadius c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (basin_range c).1.ne'
  have ha : AnalyticAt ℂ (fun w : ℂ => (basinRadius c : ℂ) * w) z :=
    analyticAt_const.fun_mul analyticAt_id
  exact (hg.analytic z hz.1).fun_div ha (mul_ne_zero hr hn)
  -- END PROOF

end LeanLibrary.ScaledIteration
