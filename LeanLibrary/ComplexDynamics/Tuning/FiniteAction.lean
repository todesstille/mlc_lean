module

public import LeanLibrary.ComplexDynamics.Tuning.RationalLifts

/-! Action on the postcritically finite locus. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.ReturnLocus

variable {c d w x y : ℂ} {m i p : ℕ} {α β : ℝ}

open CriticalRay

theorem CriticalRay.of_relation (hp : 0 < p)
    (hx : IsPeriodicPt (quadraticMap d) p ((quadraticMap d)^[i] d)) :
    PostcriticallyFinite d := by
  let f := quadraticMap d
  have he : IsPeriodicPt f p (f^[i+1] 0) := by
    rw [iterate_succ_apply,show f 0 = d from quadraticMap_zero_right d]
    exact hx
  refine ((finite_Iic (i+p)).image (fun n => f^[n] 0)).subset ?_
  rintro _ ⟨n,rfl⟩
  by_cases hn : n ≤ i
  · exact ⟨n,show n ≤ i+p by omega,rfl⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n by omega)
  have := Nat.mod_lt j hp
  refine ⟨j%p+(i+1),show j%p+(i+1) ≤ i+p by omega,?_⟩
  change f^[j%p+(i+1)] 0 = f^[i+1+j] 0
  rw [add_comm (i+1),iterate_add_apply,iterate_add_apply f j (i+1),he.iterate_mod_apply]

theorem CriticalRay.in_closure (hd : PostcriticallyFinite d) : d ∈ closure componentUnion := by
  obtain ⟨_,_,hp,hx⟩ := finite_relation hd
  rcases location hp hx with h|⟨hm,_,_,hq,_,hv,he,hl⟩
  · exact subset_closure h
  exact frontier_component_limit (critical_boundary hm hv hl hq ((square_comp _ _ _).trans he.2)).1

theorem StraightensTo.finite_iff (he : StraightensTo α β m w c d) (hw : WakeData α β m w) :
    PostcriticallyFinite c ↔ PostcriticallyFinite d := by
  obtain ⟨J,hJ⟩ := seed_exists hw
  constructor
  · intro hc
    obtain ⟨i,p,hp,hx⟩ := finite_relation hc
    obtain ⟨_,hk,h⟩ := (he.periodic_time hJ i).mp ⟨p,hp,hx⟩
    exact of_relation hk h
  · intro hd
    obtain ⟨i,p,hp,hx⟩ := finite_relation hd
    have hh := he.periodic_time hJ ((m+1)*i)
    rw [Nat.mul_div_right _ (Nat.succ_pos _)] at hh
    obtain ⟨_,hk,h⟩ := hh.mpr ⟨p,hp,hx⟩
    exact of_relation hk h

namespace Root

variable {P : Root}

theorem finite_unique (P : Root) (hy : PostcriticallyFinite y) : ∃! x, P.Acts x y := by
  by_cases h : P = cusp
  · subst P
    exact ⟨y,cusp_acts.mpr rfl,fun _ he => cusp_acts.mp he⟩
  simp_rw [P.wake_action (frame h).wake]
  exact postcritical_unique (frame h).wake hy

theorem acts_finite (he : P.Acts x y) : PostcriticallyFinite x ↔ PostcriticallyFinite y := by
  by_cases h : P = cusp
  · subst P
    rw [cusp_acts.mp he]
  exact ((P.wake_action (frame h).wake).mp he).finite_iff (frame h).wake

/-- All choices of nearby lifts converge to the unique postcritically
finite lift. Neither the approximants nor their critical orbits are restricted. -/
theorem finite_limit {ι : Type} {l : Filter ι} {C Y : ι → ℂ}
    (hy : PostcriticallyFinite y) (hx : P.Acts x y)
    (he : ∀ᶠ i in l, P.Acts (C i) (Y i)) (ht : Tendsto Y l (𝓝 y)) :
    Tendsto C l (𝓝 x) := by
  by_cases h : P = cusp
  · subst P
    rw [cusp_acts.mp hx]
    exact ht.congr' (he.mono fun _ h => (cusp_acts.mp h).symm)
  have hw := (frame h).wake
  apply unique_fiber_limit hw (he.mono fun _ ha => (P.wake_action hw).mp ha) ht
  exact Set.eq_singleton_iff_unique_mem.mpr ⟨(P.wake_action hw).mp hx,
    fun _ ha => (P.finite_unique hy).unique ((P.wake_action hw).mpr ha) hx⟩

/-- The full composition law for any two tuning factors and every
postcritically finite target, without an approximability hypothesis on x. -/
theorem finite_action (P Q : Root) (hy : PostcriticallyFinite y) (x : ℂ) :
    (P.tune Q).Acts x y ↔ ∃ z, P.Acts x z ∧ Q.Acts z y := by
  obtain ⟨f,_,he,_,hr⟩ := simultaneous (in_closure hy)
  have ha (R : Root) : R.Acts (f R) y := by simpa only [tune_cusp,he] using hr R cusp
  constructor
  · intro h
    rw [((P.tune Q).finite_unique hy).unique h (ha _)]
    exact ⟨f Q,hr P Q,ha Q⟩
  rintro ⟨z,hz,hz'⟩
  obtain rfl := (Q.finite_unique hy).unique hz' (ha Q)
  rw [(P.finite_unique ((acts_finite (ha Q)).mpr hy)).unique hz (hr P Q)]
  exact ha _

end Root
/-- A single homeomorphism on both classes, including mixed limits. -/
theorem component_pcf_tuning (hw : WakeData α β m w) :
    let S := componentUnion ∪ {d | PostcriticallyFinite d}
    ∃ T : S ≃ₜ overSet α β m w S,
      ∀ d, ∀ c : ℂ, (T d : ℂ) = c ↔ StraightensTo α β m w c d := by
  apply singleton_tuning hw
  rintro d (h|h)
  · exact union_unique hw h
  · exact postcritical_unique hw h

end LeanLibrary.Tuning
