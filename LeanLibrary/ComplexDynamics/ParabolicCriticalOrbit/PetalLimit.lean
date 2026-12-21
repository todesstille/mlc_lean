module

public import LeanLibrary.ComplexDynamics.ParabolicCriticalOrbit.Defs

public section

namespace LeanLibrary.ParabolicCriticalOrbit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots

theorem chart_converges {c a u : ℂ} {m ν : ℕ} (C : Chart c a u ν m) :
    ∀ z ∈ C.petal, Tendsto (fun n : ℕ => (quadraticMap c)^[m*n] z) atTop (𝓝 a) := by
  -- BEGIN PROOF
  rintro z ⟨W, hW, rfl⟩
  exact petal_limit C hW (fun n => iterate_chart C (fun _ hw => half_plane_drift C hw) n hW)
  -- END PROOF

end LeanLibrary.ParabolicCriticalOrbit
