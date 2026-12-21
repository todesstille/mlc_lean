module

public import LeanLibrary.ComplexDynamics.EscapePaths.ArcTime

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

local notation "J" => unitInterval
variable {α : Type*} [MetricSpace α] {γ : J → α} {K : Set J} {a b : J}


theorem erased_clock [TopologicalSpace.SeparableSpace α] (hc : Continuous γ) :
    ∃ (K : Set J) (g : J → ℝ), Retained γ K ∧ ContinuousOn g K ∧ MonotoneOn g K ∧
      ∀ a ∈ K, ∀ b ∈ K, g a = g b ↔ γ a = γ b := by
  obtain ⟨K,h,hg⟩ := retained_minimal hc
  obtain ⟨g,ht,hm,he⟩ := h.clock hc
  refine ⟨K,g,h,ht,hm,?_⟩
  have hh (a : J) (ha : a ∈ K) (b : J) (hb : b ∈ K) (hab : a ≤ b) :
      g a = g b ↔ γ a = γ b := by
    rw [he a ha b hb]
    constructor
    · intro he'
      have hv : γ b ∈ traced γ K a := he'.symm ▸ (show γ b ∈ traced γ K b from
        ⟨b,⟨hb,le_rfl⟩,rfl⟩)
      obtain ⟨x,⟨hx,hle⟩,heq⟩ := hv
      rcases hg x hx b hb heq a ha with hu|hu
      · rwa [le_antisymm hu hle]
      rw [le_antisymm hab hu]
    · intro h'
      refine Subset.antisymm (traced_mono γ K hab) ?_
      rintro _ ⟨t,⟨ht',htb⟩,rfl⟩
      rcases hg a ha b hb h' t ht' with hu|hu
      · exact ⟨t,⟨ht',hu⟩,rfl⟩
      exact ⟨a,⟨ha,le_rfl⟩,by rwa [le_antisymm (show t ≤ b from htb) hu]⟩
  intro a ha b hb
  rcases le_total a b with hl|hl
  · exact hh a ha b hb hl
  exact eq_comm.trans ((hh b hb a ha hl).trans eq_comm)

/-- Erase loops from a path in a separable metric space, keeping both
endpoints and adding no new points. -/
theorem simple_arc [TopologicalSpace.SeparableSpace α] (hc : Continuous γ) (hn : γ 0 ≠ γ 1) :
    ∃ p : J → α, Continuous p ∧ Injective p ∧ p 0 = γ 0 ∧ p 1 = γ 1 ∧ range p ⊆ range γ := by
  obtain ⟨K,g,h,hc',hm,he⟩ := erased_clock hc
  have hlt : g 0 < g 1 := lt_of_le_of_ne (hm h.start h.stop zero_le_one)
    (mt (he _ h.start _ h.stop).mp hn)
  have hp := sub_pos.mpr hlt
  let T (t : K) : J := ⟨(g t - g 0) / (g 1 - g 0),
    div_nonneg (sub_nonneg.mpr (hm h.start t.property (unitInterval.nonneg _))) hp.le,
    (div_le_one hp).mpr (sub_le_sub_right (hm t.property h.stop (unitInterval.le_one _)) _)⟩
  have ht : Continuous T :=
    (((continuousOn_iff_continuous_domRestrict.mp hc').sub continuous_const).div_const _).subtype_mk _
  have hs : Surjective T := by
    intro t
    obtain ⟨x,⟨hx,_⟩,hx'⟩ := h.intermediate hc' (fun a ha b hb => (he a ha b hb).mpr)
      h.start h.stop zero_le_one (r := g 0 + t.val * (g 1 - g 0))
      (le_add_of_nonneg_right (mul_nonneg t.property.1 hp.le))
      (by linarith [mul_le_of_le_one_left hp.le t.property.2])
    exact ⟨⟨x,hx⟩,Subtype.ext ((div_eq_iff hp.ne').mpr (by dsimp; rw [hx']; ring))⟩
  have hf (x y : K) : T x = T y ↔ γ x = γ y := by
    simp only [T,Subtype.mk.injEq,div_left_inj₀ hp.ne',sub_left_inj,he _ x.property _ y.property]
  choose u hu using (show Surjective T from hs)
  let p (t : J) := γ (u t)
  have heq (x : K) : p (T x) = γ x := (hf _ _).mp (hu _)
  let _ := isCompact_iff_compactSpace.mp h.closed.isCompact
  refine ⟨p,(ht.isClosedMap.isQuotientMap ht hs).continuous_iff.mpr ?_,?_,?_,?_,?_⟩
  · rw [show p ∘ T = γ ∘ Subtype.val from funext heq]
    exact hc.comp continuous_subtype_val
  · intro x y he'
    exact (hu x).symm.trans (((hf _ _).mpr he').trans (hu y))
  · simpa [T] using heq ⟨0,h.start⟩
  · simpa [T,hp.ne'] using heq ⟨1,h.stop⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨_,rfl⟩

end LeanLibrary.EscapePaths
