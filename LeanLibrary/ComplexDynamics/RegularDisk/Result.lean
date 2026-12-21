module

public import LeanLibrary.ComplexDynamics.RegularDisk.Map
public import LeanLibrary.ComplexDynamics.RegularDisk.Injective
public import LeanLibrary.ComplexDynamics.RegularDisk.Range
public import LeanLibrary.ComplexDynamics.RegularDisk.Count
public import LeanLibrary.ComplexDynamics.RegularDisk.Transport
public import LeanLibrary.ComplexDynamics.RegularDisk.Connect
public import LeanLibrary.ComplexDynamics.RegularDisk.Dense

public section
noncomputable section

namespace LeanLibrary.RegularDisk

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

theorem disk_minus_countable {A : Set ℂ} (ha : A.Countable) :
    IsPreconnected (unitBall \ A) := by
  rw [← projection_difference A projection_range]
  exact projection_connected (projection_countable ha projection_injective) projection_continuous

theorem regular_connected {U : Set ℂ} {f : ℂ → ℂ} (h : ProperToDisk U f) :
    IsPreconnected (regularDisk U f) :=
  disk_minus_countable (countable_branch_images h)

end LeanLibrary.RegularDisk
