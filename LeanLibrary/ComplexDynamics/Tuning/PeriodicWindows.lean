module

public import LeanLibrary.ComplexDynamics.Tuning.AngularCount

/-! Only the seed rays can reach an endpoint under periodic return. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting LeanLibrary.CharacteristicGap
open LeanLibrary.WakeBoundary LeanLibrary.DynamicalRays LeanLibrary.GapParameters
open LeanLibrary.PeriodicParameterPair LeanLibrary.ParameterRays LeanLibrary.CharacteristicPair
open LeanLibrary.ClosedWake LeanLibrary.ExternalEscape LeanLibrary.GapComponent
open LeanLibrary.InnerDirections

variable {c d w x u : ℂ} {m i j N : ℕ} {α β : ℝ} {g : ℂ → ℂ}

theorem open_subset_windows :
    openWindows α β m ⊆ closedWindows α β m := by
  rw [closedWindows,left_digit,right_digit]
  exact union_subset_union (image_mono Ioo_subset_Icc_self) (image_mono Ioo_subset_Icc_self)

theorem open_subset_gap (h : WakeData α β m w) : openWindows α β m ⊆ gapArc α β := by
  obtain ⟨hl,hm,hr⟩ := digit_bounds h
  exact union_subset (image_mono (Ioo_subset_Ioo le_rfl (hm.trans hr).le))
    (image_mono (Ioo_subset_Ioo (hl.trans hm).le le_rfl))

theorem endpoint_fixed (h : WakeData α β m w)
    (hu : u ∈ ({direction α,direction β} : Set ℂ)) :
    IsFixedPt (squareIter (m+1)) u := by
  obtain ⟨_,hg⟩ := (root_portrait h).2
  rcases hu with rfl|hu
  · exact (angle_power _ _).symm.trans hg.leftReturn
  · rw [show u = direction β from hu]
    exact (angle_power _ _).symm.trans hg.rightReturn

theorem window_edge (h : WakeData α β m w) (hu : u ∈ closedWindows α β m)
    (ho : u ∉ openWindows α β m) :
    squareIter (m+1) u ∈ ({direction α,direction β} : Set ℂ) := by
  obtain ⟨_,hg⟩ := (root_portrait h).2
  have ⟨hl,hr⟩ := inner_return hg
  rw [angle_power] at hl hr
  rw [closedWindows,left_digit,right_digit] at hu
  rcases hu with ⟨t,⟨hs,ht⟩,rfl⟩|⟨t,⟨hs,ht⟩,rfl⟩
  · rcases hs.eq_or_lt with rfl|hs
    · exact Or.inl ((angle_power _ _).symm.trans hg.leftReturn)
    rcases ht.eq_or_lt with rfl|ht
    · exact Or.inr hl
    exact (ho (Or.inl ⟨_,⟨hs,ht⟩,rfl⟩)).elim
  · rcases hs.eq_or_lt with rfl|hs
    · exact Or.inl hr
    rcases ht.eq_or_lt with rfl|ht
    · exact Or.inr ((angle_power _ _).symm.trans hg.rightReturn)
    exact (ho (Or.inr ⟨_,⟨hs,ht⟩,rfl⟩)).elim

theorem fixed_hit {f : ℂ → ℂ} (hn : 0 < N) (hp : IsPeriodicPt f N u)
    (hf : IsFixedPt f (f^[i] u)) : f^[i] u = u := by
  have hl : i ≤ N*i := Nat.le_mul_of_pos_left i hn
  calc
    _ = f^[N*i-i] (f^[i] u) := (hf.iterate _).symm
    _ = u := by rw [← iterate_add_apply,Nat.sub_add_cancel hl]; exact (hp.mul_const i).eq

theorem interior_orbit (h : WakeData α β m w) (hn : 0 < N)
    (hu : u ∈ returnAngles α β m N) (hc : u ∉ ({direction α,direction β} : Set ℂ)) (j : ℕ) :
    squareIter ((m+1)*j) u ∈ openWindows α β m := by
  by_contra he
  have hs := window_edge h (hu.2 j) he
  rw [← iter_squareIter,← iterate_succ_apply' (squareIter (m+1)) j u] at hs
  have hp : IsPeriodicPt (squareIter (m+1)) N u := by
    change (squareIter (m+1))^[N] u = u
    rw [iter_squareIter]
    exact hu.1.2
  exact hc (fixed_hit hn hp (endpoint_fixed h hs) ▸ hs)

theorem edges_return (h : WakeData α β m w)
    (hu : u ∈ ({direction α,direction β} : Set ℂ)) : u ∈ returnAngles α β m N := by
  have hf (i : ℕ) : squareIter ((m+1)*i) u = u := by
    rw [← iter_squareIter]
    exact (endpoint_fixed h hu).iterate _
  refine ⟨⟨?_,hf _⟩,fun i => ?_⟩
  · rcases hu with rfl|hu
    · exact direction_norm _
    rw [show u = direction β from hu,direction_norm]
  rw [hf,closedWindows,left_digit,right_digit]
  have ⟨hl,_,hr⟩ := digit_bounds h
  rcases hu with rfl|hu
  · exact Or.inl ⟨_,left_mem_Icc.mpr hl.le,rfl⟩
  exact Or.inr ⟨_,right_mem_Icc.mpr hr.le,(show u = direction β from hu).symm⟩

theorem root_access (h : WakeData α β m w) :
    parameterAccess w = {direction α,direction β} :=
  wake_access_pair (root_portrait h).1 (wake_long h) (root_portrait h).2.choose_spec h

theorem gap_lands_in_wake (h : WakeData α β m w) (hc : c ∈ mandelbrotSet)
    (hl : ParameterLands u c) (hu : u ∈ gapArc α β) : c ∈ closedWake α β w := by
  obtain ⟨d,x,g,hg,hd⟩ := h.witness
  refine ⟨hc,isClosed_closure.mem_of_tendsto hl ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply subset_closure
  rw [wake_identification hg hd h.left h.right]
  exact whole_window hg hd ⟨u,hu,t,ht,rfl⟩

end LeanLibrary.Tuning
