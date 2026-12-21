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

theorem bodies_intersection (hp : ∀ n, 0 < thinLevel n) (hl : Tendsto thinLevel atTop (𝓝 0)) :
    (⋂ n, greenBody (thinLevel n)) = mandelbrotSet := by
  -- BEGIN PROOF
  ext c
  rw [mem_iInter, ← height_membership]
  constructor
  · intro hc
    have hh : parameterHeight c ≤ 0 := ge_of_tendsto hl (Eventually.of_forall hc)
    have hn : 0 ≤ parameterHeight c := Polynomial.dynamicalGreen_nonneg (by simp) c
    exact hh.antisymm hn
  · intro hc n
    change parameterHeight c ≤ thinLevel n
    rw [hc]
    exact (hp n).le
  -- END PROOF

end LeanLibrary.MandelbrotConnected
