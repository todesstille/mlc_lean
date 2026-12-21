module

public import LeanLibrary.ComplexDynamics.ProperFibers.Radius
public import LeanLibrary.ComplexDynamics.ProperFibers.Compact
public import LeanLibrary.ComplexDynamics.ProperFibers.Exclude
public import LeanLibrary.ComplexDynamics.ProperFibers.Contain
public import LeanLibrary.ComplexDynamics.ProperFibers.Missing
public import LeanLibrary.ComplexDynamics.ProperFibers.Two
public import LeanLibrary.ComplexDynamics.ProperFibers.Local

public section
noncomputable section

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

theorem nearby_fibers {U V : Set ℂ} {f : ℂ → ℂ} {y : ℂ} (h : ProperToDisk U f)
    (hy : y ∈ unitBall) (ho : IsOpen V) (hi : ∀ z ∈ U, f z = y → z ∈ V) :
    ∀ᶠ w in 𝓝 y, ∀ z ∈ U, f z = w → z ∈ V := by
  obtain ⟨r,hr,hl⟩ := buffer_radius hy
  exact fiber_contained hl (discarded_missed hi (discarded_compact h hr ho))

end LeanLibrary.ProperFibers
