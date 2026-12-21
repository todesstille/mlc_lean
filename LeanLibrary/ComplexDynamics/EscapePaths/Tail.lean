module

public import LeanLibrary.ComplexDynamics.EscapePaths.Regular

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.HornCovering

variable {F : ℂ → ℂ} {D : Set ℂ} {v p z : ℂ} {k i n : ℕ} {γ : ℝ → ℂ} {b : ℝ}

/-- The tail starts at an arbitrary point with the parameter already fixed. -/
def Tail (F : ℂ → ℂ) (D : Set ℂ) (v p : ℂ) : ℕ → ℂ → Prop
  | 0, w => w = p
  | n+1, w => w ∈ D ∧ Tail F D v p n (v * F w)

theorem Tail.nz (s : Sheet F D) (hp : p ∉ D) (h : Tail F D v p n z) : z ≠ 0 := by
  induction n generalizing z with
  | zero =>
    change z = p at h
    exact fun he => hp (by rw [← h,he]; exact s.inside)
  | succ n ih =>
    intro he
    exact ih h.2 (by rw [he,s.fixed,mul_zero])

theorem Tail.marks (h : Tail F D v p n (mark F i v)) :
    (∀ j, i ≤ j → j < i+n → mark F j v ∈ D) ∧ mark F (i+n) v = p := by
  induction n generalizing i with
  | zero => exact ⟨fun _ _ _ => by omega,h⟩
  | succ n ih =>
    obtain ⟨hb,he⟩ := ih (i := i+1) h.2
    rw [show i + (n+1) = i+1+n by omega]
    refine ⟨?_,he⟩
    intro j hle hlt
    rcases hle.eq_or_lt with rfl | hj
    · exact h.1
    · exact hb _ hj hlt

def Fiber (F : ℂ → ℂ) (D : Set ℂ) (p : ℂ) (k : ℕ) : Set ℂ :=
  {u | Active F D k u ∧ mark F k u = p}

theorem Tail.fiber (h : Tail F D v p n v) : v ∈ Fiber F D p n := by
  obtain ⟨hb,he⟩ := Tail.marks (i := 0) h
  rw [zero_add] at hb he
  exact ⟨fun j hj => hb j (Nat.zero_le _) hj,he⟩

/-- At a collision the remaining tail starts at the parameter itself.
Excluding shorter fibers lets us continue using only regular inverse disks. -/
theorem Sheet.limit_fiber (s : Sheet F D) (hp : p ∉ D) (hv : v ≠ 0)
    (hshort : ∀ i < k, v ∉ Fiber F D p i) (hγ : Continuous γ)
    (hl : Tendsto γ (𝓝[<] b) (𝓝 v))
    (ha : ∀ᶠ t in 𝓝[<] b, Active F D k (γ t))
    (he : Tendsto (mark F k ∘ γ) (𝓝[<] b) (𝓝 p)) :
    v ∈ Fiber F D p k := by
  have H (n : ℕ) (hn : n ≤ k) :
      ∃ z, Tail F D v p n z ∧ Tendsto (mark F (k-n) ∘ γ) (𝓝[<] b) (𝓝 z) := by
    induction n with
    | zero => exact ⟨p,rfl,he⟩
    | succ n ih =>
      obtain ⟨z,hz,ht⟩ := ih (by omega)
      have hr : z/v ∈ regular_values := by
        refine ⟨div_ne_zero (hz.nz s hp) hv,fun h => ?_⟩
        have h' := (div_eq_one_iff_eq hv).mp h
        subst z
        exact hshort n hn hz.fiber
      let i := k-(n+1)
      have hi : i < k := by unfold i; omega
      have hh : ∀ᶠ t in 𝓝[<] b, (mark F i ∘ γ) t ∈ D ∧ ContinuousAt (mark F i ∘ γ) t :=
        ha.mono fun t hu => ⟨hu i hi, (s.analytic hu hi.le).continuousAt.comp hγ.continuousAt⟩
      have hf : Tendsto (F ∘ (mark F i ∘ γ)) (𝓝[<] b) (𝓝 (z/v)) := by
        apply (ht.div hl hv).congr'
        filter_upwards [hl.eventually (eventually_ne_nhds hv)] with t hne
        change mark F (k-n) (γ t) / γ t = F (mark F i (γ t))
        rw [show k-n = i+1 by unfold i; omega,advance,mul_div_cancel_left₀ _ hne]
      obtain ⟨w,hw,hw',ht'⟩ := s.regular_limit hr hh hf
      exact ⟨w,⟨hw,by rw [hw',mul_div_cancel₀ _ hv]; exact hz⟩,ht'⟩
  obtain ⟨w,hw,ht⟩ := H k le_rfl
  rw [Nat.sub_self] at ht
  have heq : w = v := tendsto_nhds_unique (show Tendsto γ _ (𝓝 w) from ht) hl
  subst w
  exact hw.fiber

end LeanLibrary.EscapePaths
