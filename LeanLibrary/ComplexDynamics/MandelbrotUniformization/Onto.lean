module

public import LeanLibrary.ComplexDynamics.MandelbrotUniformization.Defs

public section

namespace LeanLibrary.MandelbrotUniformization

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

theorem parameter_surjective : SurjOn parameterCoord escapingParameters puncturedBall := by
  -- BEGIN PROOF
  intro y hy
  obtain ⟨w, hw, he⟩ := inverted_bijection.1.surjOn hy.1
  have hn : w ≠ 0 := fun h => hy.2 (mem_singleton_iff.mpr (he.symm.trans ((exterior_zero hw).mpr h)))
  have hw' : w = 0 ∨ w⁻¹ ∈ escapingParameters := hw
  refine ⟨w⁻¹, hw'.resolve_left hn, ?_⟩
  simpa only [exteriorCoord, ite_eq_right hn] using he
  -- END PROOF

end LeanLibrary.MandelbrotUniformization
