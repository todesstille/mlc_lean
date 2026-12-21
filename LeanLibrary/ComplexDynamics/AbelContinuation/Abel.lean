module

public import LeanLibrary.ComplexDynamics.AbelContinuation.Defs

public section

namespace LeanLibrary.AbelContinuation

open Complex Function Filter Metric Set Topology Dynamics
open scoped Topology

theorem backward_abel {h Φ Ψ : ℂ → ℂ} {P : Set ℂ}
    (ha : IsAbelFatouCoordOn h Φ P) (hc : Compatible h Φ Ψ P)
    {z : ℂ} {n : ℕ} (hn : h^[n] z ∈ P) : Ψ (h z) = Ψ z + 1 := by
  -- BEGIN PROOF
  have he : h^[n] (h z) = h (h^[n] z) := by
    rw [← iterate_succ_apply, iterate_succ_apply']
  have hh : h^[n] (h z) ∈ P := he.symm ▸ ha.mapsTo hn
  rw [hc (h z) n hh, hc z n hn, he, ha.map_apply hn]
  abel
  -- END PROOF

end LeanLibrary.AbelContinuation
