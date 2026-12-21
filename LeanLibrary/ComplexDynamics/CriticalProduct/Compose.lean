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

theorem value_limit {c : ℂ} (hs : Tendsto Prod.snd (around c) (𝓝 c))
    (hi : Tendsto (fun p : ℕ × ℂ => iterCoord p.1 p.2) (around c) (𝓝 0)) :
    Tendsto (fun p : ℕ × ℂ => basinSeries p.2 (iterCoord p.1 p.2)) (around c) (𝓝 1) := by
  -- BEGIN PROOF
  have hz : (0 : ℂ) ∈ unitBall := by simp [unitBall]
  simpa only [Function.comp_def, (basin_series c).normalized] using
    (basin_continuous (c, 0) hz).tendsto.comp (hs.prodMk_nhds hi)
  -- END PROOF

end LeanLibrary.CriticalProduct
