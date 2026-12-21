module

public import LeanLibrary.ComplexDynamics.BranchImages.Constant
public import LeanLibrary.ComplexDynamics.BranchImages.Isolate
public import LeanLibrary.ComplexDynamics.BranchImages.Discrete
public import LeanLibrary.ComplexDynamics.BranchImages.Count
public import LeanLibrary.ComplexDynamics.BranchImages.Regular
public import LeanLibrary.ComplexDynamics.BranchImages.Origin

public section
noncomputable section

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

theorem countable_branch_images {U : Set ℂ} {f : ℂ → ℂ} (h : ProperToDisk U f) :
    (branchImages U f).Countable := by
  apply discrete_images
  apply points_discrete
  intro z hz
  exact derivative_isolated h hz (fun hd =>
    locally_nonconstant h hz (derivative_constant h hz hd))

end LeanLibrary.BranchImages
