module

public import LeanLibrary.ComplexDynamics.EscapePaths.Retention

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

/-- Local propagation of convergence on overlapping neighbourhoods
gives uniform convergence along a compact connected parameter space. -/
theorem propagate {A : Type} [TopologicalSpace A] [PreconnectedSpace A] [CompactSpace A]
    {f : ℕ → A → ℂ} {a : A} (ha : Tendsto (fun n => f n a) atTop (𝓝 v))
    (h : ∀ t, ∃ U ∈ 𝓝 t, ∀ b ∈ U, Tendsto (fun n => f n b) atTop (𝓝 v) →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ U, dist v (f n z) < ε) :
    TendstoUniformly f (fun _ => v) atTop := by
  let T := {t | Tendsto (fun n => f n t) atTop (𝓝 v)}
  have sub (t : A) : ∃ U ∈ 𝓝 t, (U ∩ T).Nonempty → U ⊆ T := by
    obtain ⟨U,hu,hU⟩ := h t
    refine ⟨U,hu,?_⟩
    rintro ⟨b,hb,hb'⟩ z hz
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [hU b hb hb' ε he] with n hn
    rw [dist_comm]; exact hn z hz
  have hc : IsClopen T := by
    constructor
    · refine isClosed_of_closure_subset fun t ht => ?_
      obtain ⟨U,hu,hU⟩ := sub t
      exact hU (mem_closure_iff_nhds.mp ht _ hu) (mem_of_mem_nhds hu)
    · apply isOpen_iff_mem_nhds.mpr
      intro t ht
      obtain ⟨U,hu,hU⟩ := sub t
      exact mem_of_superset hu (hU ⟨t,mem_of_mem_nhds hu,ht⟩)
  have heq : T = univ := hc.eq_univ ⟨a,ha⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  suffices ∀ᶠ n in atTop, ∀ z ∈ univ, dist v (f n z) < ε by simpa using this
  refine isCompact_univ.induction_on (p := fun S : Set A =>
    ∀ᶠ n in atTop, ∀ z ∈ S, dist v (f n z) < ε) (by simp) ?_ ?_ ?_
  · intro S U hs hu
    filter_upwards [hu] with n hn z hz using hn _ (hs hz)
  · intro S U hs hu
    filter_upwards [hs,hu] with n hn hm z hz using hz.elim (hn z) (hm z)
  · intro t ht
    obtain ⟨U,hu,hU⟩ := h t
    exact ⟨U,mem_nhdsWithin_of_mem_nhds hu,hU t (mem_of_mem_nhds hu)
      (show t ∈ T by rw [heq]; exact ht) ε he⟩

theorem interval_locally : LocallyPathConnectedSpace J :=
  (show IsQuotientMap (projIcc (0:ℝ) 1 zero_le_one) from isQuotientMap_projIcc).locallyPathConnectedSpace

end LeanLibrary.EscapePaths
