module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem regular_of_injective {g : ℂ → ℂ} {l : ℂ} (ha : AnalyticAt ℂ g l)
    (hi : ∃ V ∈ 𝓝 l, InjOn g V) : deriv g l ≠ 0 := by
  -- BEGIN PROOF
  exact (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).mp hi
  -- END PROOF

end LeanLibrary.BoundaryExtension
