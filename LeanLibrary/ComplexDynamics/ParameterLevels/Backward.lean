module

public import LeanLibrary.ComplexDynamics.ParameterLevels.Defs

public section

namespace LeanLibrary.ParameterLevels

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

theorem level_backward {t : ℝ} (ht : 0 < t) :
    levelCurve t ⊆ mandelPoint '' sphere (0:ℂ) (levelRadius t) := by
  -- BEGIN PROOF
  intro c hc
  have he : parameterHeight c = t := hc
  have hesc : c ∈ escapingParameters := by
    intro hm
    exact ht.ne' (he.symm.trans ((height_membership c).mpr hm))
  refine ⟨parameterCoord c, ?_, mandel_left hesc⟩
  rw [mem_sphere, dist_zero_right, parameter_modulus hesc, he, levelRadius]
  -- END PROOF

end LeanLibrary.ParameterLevels
