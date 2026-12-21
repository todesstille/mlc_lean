module

public import LeanLibrary.ComplexDynamics.Schleicher.CuspFiber

/-! Entire closed wakes shrinking to a nonzero dyadic parameter. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.ParameterRayCuts LeanLibrary.Tuning LeanLibrary.ExternalEscape
open LeanLibrary.ClosedWake LeanLibrary.Tuning.Root LeanLibrary.GapParameters
open LeanLibrary.FiniteSeparation LeanLibrary.PeriodicParameterLanding

variable {x y z u : ℂ} {B U M : Set ℂ}
variable {P Q R : Root} {a b d : ℂ} {n : ℕ}
variable {K C : Set ℂ}

private def InWindow (U : Set ℂ) {Q : Root} (g : Q ≠ cusp) : Prop :=
  gapArc (frame g).a (frame g).b ⊆ U ∧
  direction (frame g).a ∈ U ∧ direction (frame g).b ∈ U

private theorem misses_root {g : Q ≠ cusp} (h : R ≠ cusp) (hw : InWindow {ray h false}ᶜ g) :
    R.point ∉ closedWake (frame g).a (frame g).b Q.point := by
  have ha := ray_mem h false
  rw [wake_formula (frame g).wake]
  rintro (he|⟨_,hs⟩)
  · rw [he,root_access (frame g).wake] at ha
    rcases ha with ha|ha
    · exact hw.2.1 (Eq.symm ha)
    exact hw.2.2 (Eq.symm (mem_singleton_iff.mp ha))
  exact hw.1 (in_wake_angle (frame g).wake ha.2.choose_spec.2.1 ha.1 hs) (mem_singleton _)

private theorem side_on_connected (h : R ≠ cusp) (hc : IsPreconnected C)
    (hi : C ⊆ mandelbrotSet) (hn : R.point ∉ C)
    (hx : x ∈ C) (hy : y ∈ C) : x ∈ side h ↔ y ∈ side h := by
  have hne {z : ℂ} (hz : z ∈ C) : z ≠ R.point := fun e => hn (e ▸ hz)
  apply (component_test (frame h).wake (hi hx) (hi hy) (hne hx) (hne hy)).mp
  refine hc.subset_connectedComponentIn hx ?_ hy
  intro z hz
  exact fun H => H.elim (away_from_trace (direction_norm _) (hi hz) (hne hz))
    (away_from_trace (direction_norm _) (hi hz) (hne hz))

private def Captures (d u : ℂ) (K : Set ℂ) : Prop :=
  ∃ U, IsOpen U ∧ u ∈ U ∧ ∀ {Q : Root} (g : Q ≠ cusp), d ∈ side g → InWindow U g →
    closedWake (frame g).a (frame g).b Q.point ⊆ K

private theorem capture (hu : ‖u‖ = 1) (hl : ParameterLands u d)
    (hx : x ∈ mandelbrotSet) (hs : PeriodicCut d x) :
    ∃ K, Captures d u K ∧ IsClosed K ∧ x ∉ K := by
  obtain ⟨R,h,hd,hn,hne⟩ := (periodic_iff (tip_member hu hl) hx).mp hs
  have hv : u ≠ ray h false := by
    rintro rfl
    exact hd (parameter_landing_unique hl (ray_mem h false).1)
  have aux (W : Set ℂ) (hw : mandelbrotSet ∩ frontier W = {R.point}) (ho : x ∉ W)
      (he : ∀ z, (d ∈ side h ↔ z ∈ side h) → z ∈ W) :
      ∃ K, Captures d u K ∧ IsClosed K ∧ x ∉ K := by
    have hk := (isCompact_mandelbrotSet.image_of_continuousOn (collapse_continuous hw)).isClosed
    rw [collapse_image hw] at hk
    refine ⟨_,⟨_,isClosed_singleton.isOpen_compl,
      show u ∈ ({ray h false} : Set ℂ)ᶜ from hv,?_⟩,hk,fun H => ho (H.resolve_left hn).2⟩
    intro Q g hi hu' z hz
    have hw' := (frame g).wake
    have hm : closedWake (frame g).a (frame g).b Q.point ⊆ mandelbrotSet := by
      rw [wake_formula hw']
      exact insert_subset ((root_in_plane hw').symm.subset (mem_singleton _)).1 inter_subset_left
    have hj : d ∈ closedWake (frame g).a (frame g).b Q.point := by
      rw [wake_formula hw']
      exact Or.inr ⟨tip_member hu hl,hi⟩
    exact Or.inr ⟨hm hz,he _ (side_on_connected h (closed_wake_continuum hw').2.isPreconnected
      hm (misses_root h hu') hj hz)⟩
  have hw : mandelbrotSet ∩ frontier (side h) = {R.point} := root_in_plane (frame h).wake
  by_cases hj : d ∈ side h
  · exact aux _ hw (fun ht => hne (iff_of_true hj ht)) (fun _ he => he.mp hj)
  exact aux (side h)ᶜ (by rw [frontier_compl,hw])
    (fun ht => hne (iff_of_false hj ht)) (fun _ he => mt he.mpr hj)

/-- Closed periodic limbs form a neighborhood basis in M at each
nonzero dyadic tip. The angular window may be specified independently. -/
theorem dyadic_small_wake (hu : ‖u‖ = 1) (hn : u ≠ 1) (hd : squareIter n u = 1)
    (hl : ParameterLands u d) (ho : IsOpen B) (hb : d ∈ B) (hv : IsOpen U) (hi : u ∈ U) :
    ∃ (Q : Root) (g : Q ≠ cusp), d ∈ side g ∧
      closedWake (frame g).a (frame g).b Q.point ⊆ B ∧
      gapArc (frame g).a (frame g).b ⊆ U ∧
      direction (frame g).a ∈ U ∧ direction (frame g).b ∈ U := by
  have he := dyadic_periodic_fiber hu hn hd hl
  obtain ⟨A,hA,hK,hex⟩ := compact_exclusions (P := Captures d u)
    (isCompact_mandelbrotSet.diff ho) (fun x hx =>
      capture hu hl hx.1 (by
        by_contra h
        have hx' : x ∈ periodicFiber d := ⟨hx.1,h⟩
        rw [he,mem_singleton_iff] at hx'
        exact hx.2 (hx'.symm ▸ hb)))
  unfold Captures at hK
  choose! V hv' hm ha using hK
  obtain ⟨t,ht,rfl⟩ := normalized_direction hu
  have ht0 : 0 < t := ht.1.lt_of_ne (by rintro rfl; exact hn (by simp [direction]))
  obtain ⟨Q,g,hg,hs,h₁,h₂⟩ := dyadic_wake ⟨ht0,ht.2⟩ hd
    (hv.inter (hA.isOpen_biInter hv')) ⟨hi,mem_iInter₂.mpr hm⟩
  have hw := (frame g).wake
  have hj := gap_lands_in_wake hw (tip_member hu hl) hl hg
  rw [wake_formula hw] at hj
  have hs' : d ∈ side g :=
    (hj.resolve_left (dyadic_not_root hu hn hd (landing_in_impression hu hl) Q)).2
  refine ⟨Q,g,hs',?_,hs.trans inter_subset_left,h₁.1,h₂.1⟩
  intro z hz
  have hz' : z ∈ mandelbrotSet := by
    rw [wake_formula hw] at hz
    rcases hz with h|h
    · rw [show z = Q.point from h]
      exact ((root_in_plane hw).symm.subset (mem_singleton _)).1
    exact h.1
  by_contra ho'
  obtain ⟨K,hk,hnk⟩ := hex _ ⟨hz',ho'⟩
  exact hnk (ha K hk g hs' ⟨fun _ h => mem_iInter₂.mp (hs h).2 K hk,
    mem_iInter₂.mp h₁.2 K hk,mem_iInter₂.mp h₂.2 K hk⟩ hz)

end LeanLibrary.Schleicher
