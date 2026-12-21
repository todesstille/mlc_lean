module

public import LeanLibrary.ComplexDynamics.ProperFibers.Defs

public section

namespace LeanLibrary.ProperFibers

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

theorem buffer_radius {y : ℂ} (hy : y ∈ unitBall) :
    ∃ r : ℝ, r < 1 ∧ ∀ᶠ w in 𝓝 y, ‖w‖ ≤ r := by
  -- BEGIN PROOF
  obtain ⟨r, hr, h1⟩ := exists_between (mem_ball_zero_iff.mp hy)
  refine ⟨r, h1, ?_⟩
  have hn : ∀ᶠ w : ℂ in 𝓝 y, ‖w‖ < r :=
    continuous_norm.continuousAt (gt_mem_nhds hr)
  exact hn.mono fun _ hw => hw.le
  -- END PROOF

end LeanLibrary.ProperFibers
