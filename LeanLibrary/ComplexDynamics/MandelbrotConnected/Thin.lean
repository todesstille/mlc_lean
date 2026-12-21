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

theorem thin_data : (∀ n, 0 < thinLevel n) ∧ Antitone thinLevel ∧ Tendsto thinLevel atTop (𝓝 0) := by
  -- BEGIN PROOF
  have hp : (0 : ℝ) < (2 : ℝ)⁻¹ := by norm_num
  have ht : (2 : ℝ)⁻¹ < 1 := by norm_num
  exact ⟨fun n => pow_pos hp n, fun _ _ hmn => pow_right_anti₀ hp.le ht.le hmn,
    tendsto_pow_atTop_nhds_zero_of_lt_one hp.le ht⟩
  -- END PROOF

end LeanLibrary.MandelbrotConnected
