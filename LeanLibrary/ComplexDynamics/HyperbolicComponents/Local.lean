module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem regular_local {f : ℂ → ℂ} {U : Set ℂ}
    (ha : AnalyticOnNhd ℂ f U) (hd : ∀ c ∈ U, deriv f c ≠ 0) :
    IsLocalHomeomorphOn f U := by
  -- BEGIN PROOF
  intro x hx
  have hstrict := (ha x hx).hasStrictDerivAt.hasStrictFDerivAt_equiv (hd x hx)
  exact ⟨hstrict.toOpenPartialHomeomorph f, hstrict.mem_toOpenPartialHomeomorph_source, rfl⟩
  -- END PROOF

end LeanLibrary.HyperbolicComponents
