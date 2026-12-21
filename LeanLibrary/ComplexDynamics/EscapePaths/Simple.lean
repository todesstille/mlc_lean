module

public import LeanLibrary.ComplexDynamics.EscapePaths.Boundary

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {D : Set ℂ} {v p : ℂ} {k : ℕ}

theorem Sheet.fiber_fixed (s : Sheet F D) (hp : p ∉ D)
    (hshort : ∀ i < k, (Fiber F D p i).Countable)
    (h : v ∈ Fiber F D p k) : v ∉ interior (Fiber F D p k) := by
  intro hi
  let A := insert (0 : ℂ) (⋃ i ∈ Iio k, Fiber F D p i)
  have hc : A.Countable := ((finite_Iio k).countable.biUnion (fun i hi => hshort i hi)).insert 0
  have he : Exit F D k v := ⟨h.1,by rw [h.2]; exact hp⟩
  have hv : v ∉ A := by
    rintro (hz|hm)
    · exact he.param s hz
    obtain ⟨i,hm⟩ := mem_iUnion.mp hm
    obtain ⟨hi,hf⟩ := mem_iUnion.mp hm
    exact hp (hf.2 ▸ he.before i hi)
  have hb : Bornology.IsBounded (Fiber F D p k) := by
    apply (s.bd.insert p).subset
    intro w hw
    by_cases hz : k = 0
    · subst k
      exact Or.inl hw.2
    exact Or.inr (hw.1 0 (Nat.pos_of_ne_zero hz))
  obtain ⟨γ,b,hγ,hA,hn,hg⟩ := first_contact isOpen_interior (hb.subset interior_subset) hc hi hv
  have hu : γ b ≠ 0 := fun h => hA (Or.inl h)
  have hB (i : ℕ) (hi : i < k) : γ b ∉ Fiber F D p i :=
    fun hw => hA (Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hw⟩⟩))
  have hm : ∀ᶠ t in 𝓝[<] b, γ t ∈ Fiber F D p k := hg.mono fun _ h => interior_subset h
  have hw := s.limit_fiber hp hu hB hγ (hγ.continuousWithinAt)
    (hm.mono fun _ h => h.1) (tendsto_const_nhds.congr' (hm.mono fun _ h => h.2.symm))
  rcases (s.analytic hw.1 le_rfl).eventually_eq_or_eventually_ne
      (analyticAt_const (v := p)) with ht|ht
  · exact hn (mem_interior_iff_mem_nhds.mpr
      (((s.active_open k).eventually_mem hw.1).and ht))
  have hl : Tendsto γ (𝓝[<] b) (𝓝[≠] (γ b)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hγ.continuousWithinAt,
      hg.mono fun t ht he => hn (show γ b ∈ interior (Fiber F D p k) from
        (show γ t = γ b from he) ▸ ht)⟩
  obtain ⟨t,ht',ht''⟩ := (hm.and (hl.eventually ht)).exists
  exact ht'' ht'.2

/-- Countable fibers and absence of open sets of constant exit, including
targets on the boundary. No control of lifts over the ramified value is needed. -/
theorem Sheet.countable (s : Sheet F D) (hp : p ∉ D) (k : ℕ) :
    (Fiber F D p k).Countable := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    apply IsLindelof.of_coe.countable_of_isDiscrete
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro v h
    rcases (s.analytic h.1 le_rfl).eventually_eq_or_eventually_ne
        (analyticAt_const (v := p)) with ht|ht
    · exact False.elim (s.fiber_fixed hp ih h (mem_interior_iff_mem_nhds.mpr
        (((s.active_open k).eventually_mem h.1).and ht)))
    obtain ⟨U,hU,ho,hm⟩ := _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp ht)
    refine ⟨U,ho,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hm,h⟩)⟩
    intro u hu
    by_contra hn
    exact hU hu.1 hn hu.2.2

/-- Every solution of a finite first-exit equation is simple, including a
solution whose final mark is on the boundary of the domain. -/
theorem Exit.simple (h : Exit F D k v) (s : Sheet F D) : deriv (mark F k) v ≠ 0 := by
  apply h.simple_of_nonconstant s
  intro he
  exact s.fiber_fixed h.exit (fun i _ => s.countable h.exit i) (k := k) (v := v)
    ⟨h.before,rfl⟩ (mem_interior_iff_mem_nhds.mpr
      (((s.active_open k).eventually_mem h.before).and he))

end LeanLibrary.EscapePaths
