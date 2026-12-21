module

public import LeanLibrary.ComplexDynamics.BranchImages.Defs

public section

namespace LeanLibrary.BranchImages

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

theorem regular_origin {U : Set ℂ} {f : ℂ → ℂ} (hd : deriv f 0 = 1)
    (hu : ∀ z ∈ U, f z = 0 → z = 0) : (0 : ℂ) ∈ regularDisk U f := by
  -- BEGIN PROOF
  refine ⟨mem_ball_zero_iff.mpr (by simp), ?_⟩
  rintro ⟨z, hz, he⟩
  obtain rfl := hu z hz.1 he
  exact one_ne_zero (hd.symm.trans hz.2)
  -- END PROOF

end LeanLibrary.BranchImages
