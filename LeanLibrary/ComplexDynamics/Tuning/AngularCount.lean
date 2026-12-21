module

public import LeanLibrary.ComplexDynamics.Tuning.ReturnWords

/-! Exact count of periodic directions staying in both closed windows. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting LeanLibrary.DynamicalRays
open LeanLibrary.RayExceptions LeanLibrary.ExternalEscape

variable {w x y u v : ℂ} {m i j N : ℕ} {α β : ℝ}

def returnAngles (α β : ℝ) (m N : ℕ) :=
  {u | periodicDirection ((m+1)*N) u ∧
    ∀ j : ℕ, squareIter ((m+1)*j) u ∈ closedWindows α β m}

theorem orbit_read (h : WakeData α β m w) (hu : u ∈ returnAngles α β m N) (i : Fin N) :
    (squareIter (m+1))^[i.val] u ∈ digitArc α β m (digits α β m N u i) := by
  have ht := hu.2 i
  rw [← iter_squareIter] at ht
  unfold digits
  rcases ht with ht|ht <;> rw [read_digit h ht] <;> assumption

theorem word_realized (h : WakeData α β m w) (hn : 0 < N) (s : Fin N → Bool) :
    ∃! u, u ∈ returnAngles α β m N ∧ digits α β m N u = s := by
  obtain ⟨t,⟨ht,he⟩,hi⟩ := word_fixed h hn s
  obtain ⟨hp,hq⟩ := (word_trace (u:=direction t) h s ht).mp (congrArg direction he.symm)
  refine ⟨direction t,⟨⟨⟨direction_norm _,by rw [← iter_squareIter]; exact hp⟩,?_⟩,
    funext fun i => read_digit h (hq i)⟩,?_⟩
  · intro j
    have hr : IsPeriodicPt (squareIter (m+1)) N (direction t) := hp
    rw [← iter_squareIter, ← hr.iterate_mod_apply j]
    have hv := hq ⟨j%N,Nat.mod_lt _ hn⟩
    cases hx : s ⟨j%N,Nat.mod_lt _ hn⟩ <;> rw [hx] at hv
    · exact Or.inl hv
    · exact Or.inr hv
  · rintro u ⟨hu,hz⟩
    have hq' := orbit_read h hu (⟨0,hn⟩ : Fin N)
    obtain ⟨y,⟨x,hx,rfl⟩,hy⟩ := hq'
    let b := digits α β m N u ⟨0,hn⟩
    let a := pullAngle α β m b x
    have haa : a ∈ Icc α β := pull_maps h b hx
    have hay : direction a = u := hy
    have ha := (word_trace (u:=u) h s haa).mpr
      ⟨by rw [iter_squareIter,hu.1.2,hay],fun i => hz ▸ orbit_read h hu i⟩
    have hv := gap_injective (root_portrait h).2.choose_spec.upper (word_maps h s haa) haa
      (ha.symm.trans hay.symm)
    exact hay.symm.trans (congrArg direction (hi a ⟨haa,hv⟩))

theorem angular_count (h : WakeData α β m w) (hn : 0 < N) :
    (returnAngles α β m N).ncard = 2^N := by
  have hb : BijOn (digits α β m N) (returnAngles α β m N) univ := by
    refine ⟨fun _ _ => mem_univ _, fun u hu v hv he => ?_,fun s _ => ?_⟩
    · exact (word_realized h hn _).unique ⟨hu,he⟩ ⟨hv,rfl⟩
    · exact (word_realized h hn s).exists
  rw [hb.ncard_eq,ncard_univ,Nat.card_fun]
  simp

end LeanLibrary.Tuning
