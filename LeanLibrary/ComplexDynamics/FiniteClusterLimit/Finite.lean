module

public import LeanLibrary.ComplexDynamics.FiniteClusterLimit.Defs

public section

namespace LeanLibrary.FiniteClusterLimit

open Complex Function Filter Metric Set Topology
open scoped Topology

theorem arc_distance_zero {f : ℝ → ℂ} {x y : ℂ} (hf : (endPoints f).Finite)
    (hs : ∀ r : ℝ, 0 < r → r < dist y x → r ∈ (fun z => dist z x) '' endPoints f) :
    y = x := by
  -- BEGIN PROOF
  by_contra hn
  have hp := dist_pos.mpr hn
  have hsub : Ioo (0 : ℝ) (dist y x) ⊆ (fun z ↦ dist z x) '' endPoints f :=
    fun r hr ↦ hs r hr.1 hr.2
  exact (Ioo_infinite hp) ((hf.image (fun z ↦ dist z x)).subset hsub)
  -- END PROOF

end LeanLibrary.FiniteClusterLimit
