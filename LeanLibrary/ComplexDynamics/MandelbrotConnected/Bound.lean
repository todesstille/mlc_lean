module

public import LeanLibrary.ComplexDynamics.MandelbrotConnected.Defs

public section

namespace LeanLibrary.MandelbrotConnected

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
open LeanLibrary.HighPotential
open LeanLibrary.HighInjectivity
open LeanLibrary.HighUniformization
open LeanLibrary.HighStability
open LeanLibrary.CriticalCoordinate
open LeanLibrary.ParameterContinuity
open LeanLibrary.CriticalProduct
open LeanLibrary.ParameterRoots
open LeanLibrary.ParameterAnalyticity
open LeanLibrary.ParameterInfinity
open LeanLibrary.ExteriorProperness
open LeanLibrary.ProperDiskMap
open LeanLibrary.BranchImages
open LeanLibrary.RegularDisk
open LeanLibrary.ProperFibers
open LeanLibrary.ConstantPortrait
open LeanLibrary.DiskDegreeOne
open LeanLibrary.ExternalCoordinate
open LeanLibrary.MandelbrotUniformization
open LeanLibrary.ParameterLevels
open LeanLibrary.DecreasingContinua

theorem body_bound {t : ℝ} (ht : 0 ≤ t)
    (hl : ∀ c : ℂ, 2 ≤ ‖c‖ → Real.log (‖c‖/2) ≤ parameterHeight c) :
    greenBody t ⊆ closedBall (0:ℂ) (2*Real.exp t) := by
  -- BEGIN PROOF
  intro c hc
  apply mem_closedBall_zero_iff.mpr
  by_cases hn : 2 ≤ ‖c‖
  · have hh : parameterHeight c ≤ t := hc
    have he := Real.exp_le_exp.mpr ((hl c hn).trans hh)
    have hp : 0 < ‖c‖ / 2 := by linarith
    rw [Real.exp_log hp] at he
    linarith
  · have he : 1 ≤ Real.exp t := Real.one_le_exp_iff.mpr ht
    linarith [lt_of_not_ge hn]
  -- END PROOF

end LeanLibrary.MandelbrotConnected
