module

public import LeanLibrary.ComplexDynamics.LavaursFibers.Result
public import Mathlib.Topology.MetricSpace.Closeds

/-! Compact limits and clipped paths for Kapiamba (v1), Lemma 3.4. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PathLimits

open Complex Function Set Filter Metric Topology

open TopologicalSpace LeanLibrary.JuliaPassage
open LeanLibrary.DecreasingContinua
local notation "J" => unitInterval
variable {P : ℕ → J → ℂ} {d : ℕ → ℕ} {S T : Set ℂ} {x y : ℂ} {r : ℝ}

/-- The properties of Hausdorff convergence used for localization. -/
structure Limit (P : ℕ → J → ℂ) (S : Set ℂ) : Prop where
  compact : IsCompact S
  connected : IsPreconnected S
  outer : near P S
  attain : ∀ x ∈ S, ∃ t : ℕ → J, Tendsto (fun n => P n (t n)) atTop (𝓝 x)

theorem close_point (U V : NonemptyCompacts ℂ) (hu : x ∈ (U : Set ℂ)) :
    ∃ y ∈ (V : Set ℂ), dist x y ≤ dist U V := by
  obtain ⟨y,hy,he⟩ := V.isCompact.exists_infDist_eq_dist V.nonempty x
  refine ⟨y,hy,?_⟩
  rw [← he,TopologicalSpace.NonemptyCompacts.dist_eq]
  exact infDist_le_hausdorffDist_of_mem hu (hausdorffEDist_ne_top_of_nonempty_of_bounded
    U.nonempty V.nonempty U.isCompact.isBounded V.isCompact.isBounded)

variable {F : ℕ → NonemptyCompacts ℂ} {U : NonemptyCompacts ℂ}

theorem attain (hf : Tendsto F atTop (𝓝 U)) (hx : x ∈ (U : Set ℂ)) :
    ∃ v : ℕ → ℂ, (∀ n, v n ∈ (F n : Set ℂ)) ∧ Tendsto v atTop (𝓝 x) := by
  choose v hv he using fun n => close_point U (F n) hx
  refine ⟨v,hv,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hf ε hε] with n hn
  rw [dist_comm]; exact (he n).trans_lt ((dist_comm _ _).trans_lt hn)

theorem upper (hf : Tendsto F atTop (𝓝 U)) {v : ℕ → ℂ}
    (hv : ∀ n, v n ∈ (F n : Set ℂ)) :
    ∃ (l : ℕ → ℕ) (z : ℂ), Tendsto l atTop atTop ∧ z ∈ (U : Set ℂ) ∧
      Tendsto (v ∘ l) atTop (𝓝 z) := by
  choose w hw he using fun n => close_point (F n) U (hv n)
  obtain ⟨z,hz,l,hl,ht⟩ := U.isCompact.tendsto_subseq hw
  refine ⟨l,z,hl.tendsto_atTop,hz,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (hf.comp hl.tendsto_atTop) _ (half_pos hε),
    Metric.tendsto_nhds.mp ht _ (half_pos hε)] with n hn hn'
  exact (dist_triangle _ (w (l n)) _).trans_lt
    ((add_lt_add ((he _).trans_lt hn) hn').trans_eq (add_halves ε))

end LeanLibrary.PathLimits
