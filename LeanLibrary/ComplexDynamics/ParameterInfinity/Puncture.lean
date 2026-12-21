module

public import LeanLibrary.ComplexDynamics.ParameterInfinity.Defs

public section

namespace LeanLibrary.ParameterInfinity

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

theorem inversion_near (hs : ball (0 : ℂ) (1/2) ⊆ exteriorDomain) :
    ∀ᶠ w : ℂ in 𝓝[≠] 0, w⁻¹ ∈ escapingParameters := by
  -- BEGIN PROOF
  have hb : ∀ᶠ w : ℂ in 𝓝[≠] 0, w ∈ ball (0 : ℂ) (1 / 2) :=
    nhdsWithin_le_nhds (ball_mem_nhds 0 (by norm_num))
  have hz : ∀ᶠ w : ℂ in 𝓝[≠] 0, w ∈ ({0} : Set ℂ)ᶜ := self_mem_nhdsWithin
  filter_upwards [hb, hz] with w hw hn
  have he : w = 0 ∨ w⁻¹ ∈ escapingParameters := hs hw
  exact he.resolve_left (by simpa only [mem_compl_iff, mem_singleton_iff] using hn)
  -- END PROOF

end LeanLibrary.ParameterInfinity
