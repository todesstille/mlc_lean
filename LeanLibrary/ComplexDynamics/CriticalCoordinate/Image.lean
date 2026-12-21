module

public import LeanLibrary.ComplexDynamics.CriticalCoordinate.Defs

public section

namespace LeanLibrary.CriticalCoordinate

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

theorem parameter_range {c : ℂ} (hc : c ∈ escapingParameters) (he : ‖parameterCoord c‖ = basinRadius c ^ 2) :
    parameterCoord c ∈ puncturedBall := by
  -- BEGIN PROOF
  obtain ⟨hp, hl⟩ := radius_outside hc
  have hn : 0 < ‖parameterCoord c‖ := by rw [he]; positivity
  have ht : ‖parameterCoord c‖ < 1 := by
    rw [he]
    simpa only [one_pow] using pow_lt_pow_left₀ hl hp.le (by decide : (2 : ℕ) ≠ 0)
  exact ⟨mem_ball_zero_iff.mpr ht, mem_singleton_iff.not.mpr (norm_pos_iff.mp hn)⟩
  -- END PROOF

end LeanLibrary.CriticalCoordinate
