module

public import LeanLibrary.ComplexDynamics.DiskDegreeOne.Defs

public section

namespace LeanLibrary.DiskDegreeOne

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

theorem propagate_single {P : ℂ → Prop} {S : Set ℂ} (hs : IsPreconnected S)
    (hl : ∀ y ∈ S, ∀ᶠ w in 𝓝[S] y, P y ↔ P w)
    (h0 : (0 : ℂ) ∈ S) (hp : P 0) : ∀ y ∈ S, P y := by
  -- BEGIN PROOF
  have hc := clopen_on_subtype (S := S) (P := P) (local_on_subtype (S := S) (P := P) hl)
  intro y hy
  exact (constant_on_subtype (P := P) hs hc h0 hy).mp hp
  -- END PROOF

end LeanLibrary.DiskDegreeOne
