module

public import LeanLibrary.ComplexDynamics.CriticalProduct.Defs

public section

namespace LeanLibrary.CriticalProduct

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

theorem orbit_analytic (n : ℕ) : AnalyticOnNhd ℂ (criticalIter n) univ := by
  -- BEGIN PROOF
  induction n with
  | zero => exact analyticOnNhd_id
  | succ n ih =>
    have he : criticalIter (n+1) = fun c : ℂ => criticalIter n c ^ 2 + c := by
      funext c
      simp only [criticalIter, Function.iterate_succ_apply', quadraticMap_def]
    rw [he]
    intro c hc
    exact ((ih c hc).fun_pow 2).fun_add analyticAt_id
  -- END PROOF

end LeanLibrary.CriticalProduct
