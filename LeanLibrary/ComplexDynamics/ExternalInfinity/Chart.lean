module

public import LeanLibrary.ComplexDynamics.ExternalInfinity.Defs

public section

namespace LeanLibrary.ExternalInfinity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries

theorem chart_of_regular {g : ℂ → ℂ} (ha : AnalyticAt ℂ (inverseValue g) 0)
    (hd : deriv (inverseValue g) 0 = 1)
    (he : ∀ z, (externalPoint g z)⁻¹ = inverseValue g z) : smallChart g := by
  -- BEGIN PROOF
  have hn : deriv (inverseValue g) 0 ≠ 0 := by rw [hd]; exact one_ne_zero
  obtain ⟨V, hV, hi⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).mpr hn
  refine ⟨V, hV, ?_⟩
  intro z hz w hw hh
  exact hi hz hw (by simpa only [he] using congrArg Inv.inv hh)
  -- END PROOF

end LeanLibrary.ExternalInfinity
