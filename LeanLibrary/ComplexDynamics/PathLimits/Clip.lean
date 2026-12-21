module

public import LeanLibrary.ComplexDynamics.PathLimits.Connected
public import Mathlib.Topology.MetricSpace.Closeds

/-! PathLimits — Clip. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PathLimits

open Complex Function Set Filter Metric Topology

open TopologicalSpace LeanLibrary.JuliaPassage
open LeanLibrary.DecreasingContinua
local notation "J" => unitInterval
variable {P : ℕ → J → ℂ} {d : ℕ → ℕ} {S T : Set ℂ} {x y : ℂ} {r : ℝ}

theorem clip {p : J → ℂ} (hc : Continuous p) {s t : J}
    (hs : dist (p s) x < r) (ht : r < dist (p t) x) :
    ∃ g : J → J, Continuous g ∧ g 0 = s ∧ dist (p (g 1)) x = r ∧
      ∀ i, p (g i) ∈ closedBall x r := by
  have : PathConnectedSpace J :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0:ℝ) 1).isPathConnected
      ⟨0,left_mem_Icc.mpr zero_le_one⟩)
  let a := PathConnectedSpace.somePath s t
  let R (i : J) := dist (p (a i)) x
  have hr : Continuous R := (hc.comp a.continuous).dist continuous_const
  have h₀ : R 0 < r := by simpa [R] using hs
  have h₁ : r < R 1 := by simpa [R] using ht
  obtain ⟨j,hj,h⟩ := (isClosed_le continuous_const hr).isCompact.exists_isLeast
    (show {i | r ≤ R i}.Nonempty from ⟨1,h₁.le⟩)
  have he : R j = r := by
    have h' : Continuous (fun i : J => min i j) := continuous_id.min continuous_const
    have hz : (0:J) ≤ j := j.property.1
    have ho : j ≤ (1:J) := j.property.2
    have hm : r ∈ Icc (R (min 0 j)) (R (min 1 j)) := by
      rw [min_eq_left hz,min_eq_right ho]
      exact ⟨h₀.le,hj⟩
    obtain ⟨l,hl⟩ := intermediate_value_univ (0:J) 1 (hr.comp h') hm
    change R (min l j) = r at hl
    have hl' := le_antisymm (min_le_right l j) (h (show min l j ∈ {i | r ≤ R i} from hl.ge))
    rwa [hl'] at hl
  refine ⟨fun i => a (min i j),a.continuous.comp (continuous_id.min continuous_const),?_,?_,?_⟩
  · simp only [min_eq_left (show (0:J) ≤ j from j.property.1),a.source]
  · simp only [min_eq_right (show j ≤ (1:J) from j.property.2)]
    exact he
  · intro i
    change R (min i j) ≤ r
    by_contra! h'
    have hle : j ≤ min i j := h h'.le
    rw [le_antisymm (min_le_right i j) hle,he] at h'
    exact lt_irrefl _ h'

end LeanLibrary.PathLimits
