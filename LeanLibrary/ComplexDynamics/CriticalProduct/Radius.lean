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

theorem local_factor {c : ℂ} (hc : c ∈ escapingParameters) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ b in 𝓝 c, b ∈ escapingParameters ∧ basinRadius b ≤ r := by
  -- BEGIN PROOF
  obtain ⟨hp, hlt⟩ := radius_outside hc
  obtain ⟨r, hr, hr₁⟩ := exists_between hlt
  refine ⟨r, hp.trans hr, hr₁, ?_⟩
  have he : ∀ᶠ b in 𝓝 c, b ∈ escapingParameters := escaping_open.mem_nhds hc
  have hb : ∀ᶠ b in 𝓝 c, basinRadius b < r :=
    continuous_basin_radius.continuousAt.eventually_lt continuousAt_const hr
  filter_upwards [he, hb] with b heb hbr
  exact ⟨heb, hbr.le⟩
  -- END PROOF

end LeanLibrary.CriticalProduct
