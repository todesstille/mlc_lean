module

public import LeanLibrary.ComplexDynamics.Schleicher.ArcSeparation

/-! Complementary gaps of the angular Cantor set. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.ExternalEscape LeanLibrary.MarkedWake LeanLibrary.Tuning.Root
open LeanLibrary.SatelliteNesting LeanLibrary.GapParameters LeanLibrary.TrappedReturn
open LeanLibrary.Tuning.CriticalRay LeanLibrary.WindowFrontier LeanLibrary.ExteriorSector

variable {x y z u v s : ℂ} {U : Set ℂ}
variable {α β : ℝ} {a b c d w : ℂ} {m n : ℕ}
variable {l t q : ℝ}
variable {H : ℂ ≃ₜ ℂ} {A : ℂ → ℂ}

/-- This includes the gap from the second characteristic ray back to
the first one. Real lifts allow either cyclic position. -/
structure CantorGap (α β : ℝ) (m : ℕ) (l q : ℝ) : Prop where
  lower : l < q
  upper : q < l+1
  left : direction l ∈ angularCantor α β m
  right : direction q ∈ angularCantor α β m
  empty : Disjoint (gapArc l q) (angularCantor α β m)

theorem cantor_gap (hw : WakeData α β m w) (hu : ‖u‖ = 1) (hn : u ∉ angularCantor α β m) :
    ∃ l q, CantorGap α β m l q ∧ u ∈ gapArc l q := by
  let L := direction ⁻¹' angularCantor α β m
  have hc : IsClosed L := (cantor_compact _ _ _).isClosed.preimage (by unfold direction; fun_prop)
  have hl : α ∈ L := endpoint_cantor hw (Or.inl rfl)
  have hr : β ∈ L := endpoint_cantor hw (Or.inr rfl)
  have hend : α+1 ∈ L := by
    change direction (α+1) ∈ angularCantor α β m
    rw [show direction (α+1) = direction α by simpa using direction_periodic α 1]
    exact hl
  obtain ⟨t,ht,rfl,ht'⟩ := lift_off_ends hu
    (show direction α ≠ u from fun e => hn (e ▸ (show direction α ∈ angularCantor α β m from hl)))
    (show direction β ≠ u from fun e => hn (e ▸ (show direction β ∈ angularCantor α β m from hr)))
  obtain ⟨l,⟨hl',hL⟩,hmax⟩ := (isCompact_Icc.inter_right hc).exists_isMaxOn
    (show (Icc α t ∩ L).Nonempty from ⟨α,left_mem_Icc.mpr ht.1.le,hl⟩) continuousOn_id
  obtain ⟨q,⟨hr',hR⟩,hmin⟩ := (isCompact_Icc.inter_right hc).exists_isMinOn
    (show (Icc t (α+1) ∩ L).Nonempty from ⟨α+1,right_mem_Icc.mpr ht.2.le,hend⟩) continuousOn_id
  have h₁ := hl'.2.lt_of_ne (by rintro rfl; exact hn hL)
  have h₂ := hr'.1.lt_of_ne (by rintro rfl; exact hn hR)
  have ha := (root_portrait hw).2.choose_spec
  have h₃ : q < l+1 := by
    rcases lt_or_gt_of_ne ht' with h|h
    · have hq : q ≤ β := hmin ⟨⟨h.le,ha.upper.le⟩,hr⟩
      linarith [ha.upper,hl'.1]
    have hb : β ≤ l := hmax ⟨⟨ha.lower.le,h.le⟩,hr⟩
    linarith [ha.lower,hr'.2]
  refine ⟨l,q,⟨h₁.trans h₂,h₃,hL,hR,disjoint_left.mpr ?_⟩,t,⟨h₁,h₂⟩,rfl⟩
  rintro _ ⟨s,hs,rfl⟩ he
  rcases le_total s t with h|h
  · exact hs.1.not_ge (hmax ⟨⟨hl'.1.trans hs.1.le,h⟩,he⟩)
  exact hs.2.not_ge (hmin ⟨⟨h,hs.2.le.trans hr'.2⟩,he⟩)

private theorem projected_between (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hn : u ≠ v) :
    ∃ z, ‖z‖ = 1 ∧ u ≠ z ∧ z ≠ v ∧ cyclicSum u z v = -Real.pi := by
  obtain ⟨a,_,rfl⟩ := normalized_direction hu
  obtain ⟨b,hb,rfl,_⟩ := lift_off_ends hv hn hn
  obtain ⟨s,hs,hs'⟩ := exists_between hb.1
  exact ⟨_,direction_norm s,arc_end_distinct hs (hs'.trans hb.2),
    arc_end_distinct hs' (by linarith [hb.2]),ordered_sum hs hs' hb.2⟩

theorem CantorGap.project (h : CantorGap α β m l q) (hw : WakeData α β m w)
    (ha : AccessMap α β m c d H A)
    (hh : Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H) :
    A (direction l) = A (direction q) ∧ ∃ n, squareIter n (A (direction l)) = 1 := by
  have he : A (direction l) = A (direction q) := by
    by_contra hn
    obtain ⟨z,hz,h₁,h₂,ho⟩ := projected_between (ha.unit h.left) (ha.unit h.right) hn
    have hu : ∃ v ∈ angularCantor α β m, A v = z := by
      by_cases h : avoidsAnchor z
      · exact (ha.nondyadic hw hh hz h).exists
      obtain ⟨k,hk⟩ := not_forall.mp h
      obtain ⟨x,y,_,he⟩ := ha.dyadic hw hh (not_not.mp hk)
      exact ⟨x,he.symm.subset (mem_insert _ _)⟩
    obtain ⟨v,hv,rfl⟩ := hu
    rw [ha.order hh h.left hv h.right h₁ h₂ (Ne.symm hn)] at ho
    exact disjoint_left.mp h.empty ((gap_order (cantor_unit hv)
      h.lower h.upper (fun e => h₁ (congrArg A e.symm)) (fun e => h₂ (congrArg A e))).mpr ho) hv
  refine ⟨he,?_⟩
  by_contra! hne
  exact arc_end_distinct h.lower h.upper (ha.decode hw hh ha hh h.left h.right he hne)

end LeanLibrary.Schleicher
