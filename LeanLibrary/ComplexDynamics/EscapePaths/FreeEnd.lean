module

public import LeanLibrary.ComplexDynamics.EscapePaths.ParentEnd

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

variable {G : ℕ → ℂ × ℂ → ℂ} {B : ℕ → ℂ → ℂ} {C : ℕ → J → ℂ → ℂ}

variable {E : ℕ → ℂ → Set ℂ}

variable {X Y A : ℂ → ℂ} {m : ℕ → ℤ}

variable {W H : ℕ → J → ℂ → ℂ} {n : ℕ}

variable {C₁ C₂ : ℕ → J → ℂ → ℂ} {b₁ b₂ q₁ q₂ : J → ℂ} {η : ℝ}

variable {l N : ℕ} {uₙ : ℕ → J → ℂ}

variable {U : ℂ → ℂ} {M : Set ℂ}

variable {x y : ℕ → ℂ} {φ : ℕ → ℕ}

open TauCeti

variable {Ω : Set ℂ} {gₙ : ℕ → ℂ → ℂ} {ξ : ℕ → ℂ}


open LeanLibrary.OutgoingRigidity
variable {s z A₀ : ℂ} {L : ℝ}


theorem Branches.between (h : Branches F D S Ω g gₙ) (hz : u ∈ Ω) (i j : ℕ) :
    History F D (gₙ (i+j) u) (gₙ i u) j := by
  induction j with
  | zero => exact ⟨by simp,rfl⟩
  | succ j ih =>
    exact (show History F D (gₙ (i+j+1) u) (gₙ (i+j) u) 1 from
      ⟨by intro m hm; have : m = 0 := by omega
          subst m; exact h.inside _ hz,h.step _ u hz⟩).append ih

/-- Following the inverse tower past the *last* postcritical limit.
While the limiting value stays marked, its time strictly decreases. -/
theorem Branches.free_end_planar (h : Branches F D (post F)ᶜ (high r) g gₙ)
    (hs : Planar F D) (hd : Pullable F D)
    (hi : Injective (fun n : ℕ => F^[n] 1))
    (ht : Tendsto g atHeight (𝓝 a)) (ha : a ∈ D) (hn : a ≠ 0) :
    ∃ n, ∃ v ∈ D, v ∈ (post F)ᶜ ∧ Tendsto (gₙ n) atHeight (𝓝 v) ∧ History F D v a n := by
  suffices hh : ∀ j i : ℕ, ∀ b : ℂ, Tendsto (gₙ i) atHeight (𝓝 b) → b ∈ D → b ≠ 0 →
      History F D b a i → (∀ m : ℕ, F^[m] 1 = b → m < j) →
      ∃ n, ∃ v ∈ D, v ∈ (post F)ᶜ ∧ Tendsto (gₙ n) atHeight (𝓝 v) ∧ History F D v a n by
    by_cases h₀ : a ∈ post F
    · obtain ⟨j,hj⟩ := (mem_insert_iff.mp h₀).resolve_left hn
      exact hh (j+1) 0 a (by rwa [h.start]) ha hn ⟨by simp,rfl⟩
        (fun m hm => by rw [hi (hm.trans hj.symm)]; omega)
    exact ⟨0,a,ha,h₀,by rwa [h.start],⟨by simp,rfl⟩⟩
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro i b hb hbD hnz hH hj
    by_cases hm : b ∈ post F
    · obtain ⟨m,hm'⟩ := (mem_insert_iff.mp hm).resolve_left hnz
      have hl : Tendsto (F ∘ gₙ (i+1)) atHeight (𝓝 b) :=
        hb.congr' ((above r).mono fun _ hz => (h.step _ _ hz).symm)
      obtain ⟨v,hv,he,hv'⟩ := hd (h.analytic _).continuousOn
        (h.inside i) hnz hl (by
          filter_upwards [above r] with z hz
          rw [h.step i z hz]
          exact fun he => h.avoids i hz (he.symm ▸ hm))
      refine ih m (hj m hm') (i+1) v hv' hv (by rintro rfl; exact hnz (he.symm.trans hs.fixed))
        ?_ ?_
      · exact (show History F D v b 1 from
          ⟨by intro l hl; have : l = 0 := by omega
              subst l; exact hv,he⟩).append hH
      intro l hl
      have heq : F^[l+1] 1 = F^[m] 1 := by rw [iterate_succ_apply',hl,he]; exact hm'.symm
      exact hi heq ▸ Nat.lt_succ_self l
    exact ⟨i,b,hbD,hm,hb,hH⟩

theorem Branches.free_end (h : Branches F D (post F)ᶜ (high r) g gₙ)
    (hs : Sheet F D) (hd : DisksAt F D 1)
    (hi : Injective (fun n : ℕ => F^[n] 1))
    (ht : Tendsto g atHeight (𝓝 a)) (ha : a ∈ D) (hn : a ≠ 0) :
    ∃ n, ∃ v ∈ D, v ∈ (post F)ᶜ ∧ Tendsto (gₙ n) atHeight (𝓝 v) ∧ History F D v a n :=
  Branches.free_end_planar h hs.planar (hs.pullable hd) hi ht ha hn

end LeanLibrary.EscapePaths
