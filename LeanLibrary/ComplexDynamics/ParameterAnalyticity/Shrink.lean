module

public import LeanLibrary.ComplexDynamics.ParameterAnalyticity.Defs

public section

namespace LeanLibrary.ParameterAnalyticity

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

theorem root_patch {c : ℂ} {V : Set ℂ} (hc : c ∈ escapingParameters) (hv : V ∈ 𝓝 c)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ z ∈ V, orbitProduct n z ∈ slitPlane) :
    ∃ U : Set ℂ, IsOpen U ∧ c ∈ U ∧ U ⊆ escapingParameters ∧
      ∀ᶠ n in atTop, DifferentiableOn ℂ (orbitRoot n) U := by
  -- BEGIN PROOF
  refine ⟨interior V ∩ escapingParameters, isOpen_interior.inter escaping_open,
    ⟨mem_interior_iff_mem_nhds.mpr hv, hc⟩, inter_subset_right, ?_⟩
  filter_upwards [hs] with n hn
  intro z hz
  exact (root_analytic_at hz.2 (hn z (interior_subset hz.1))).differentiableAt.differentiableWithinAt
  -- END PROOF

end LeanLibrary.ParameterAnalyticity
