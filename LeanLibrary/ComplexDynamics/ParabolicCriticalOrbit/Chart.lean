module

public import LeanLibrary.ComplexDynamics.ParabolicCriticalOrbit.Defs

public section

namespace LeanLibrary.ParabolicCriticalOrbit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots

theorem return_chart {c a : ℂ} {m ν : ℕ}
    (ht : Dynamics.HasParabolicPetalNumber ((quadraticMap c)^[m]) a ν) :
    ∃ u : ℂ, Nonempty (Chart c a u ν m) := by
  -- BEGIN PROOF
  obtain ⟨hν, h, ha, hn, he⟩ :=
    Dynamics.hasParabolicPetalNumber_iff_exists_eventuallyEq_pow_mul.mp ht
  obtain ⟨U, hcard, hdir⟩ := count_directions hν hn
  have hU : U.Nonempty := Finset.card_pos.mp (hcard.symm ▸ hν)
  obtain ⟨u, hu⟩ := hU
  exact ⟨u, chart_exists ht ha rfl he (hdir u hu)⟩
  -- END PROOF

end LeanLibrary.ParabolicCriticalOrbit
