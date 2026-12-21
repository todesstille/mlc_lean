module

public import LeanLibrary.ComplexDynamics.EscapePaths.FirstDrift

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


local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {x y : ℕ → ℂ → ℂ} {Z : ℕ → J → ℂ} {A₀ : ℂ}

theorem target_lift (hg : Continuous g) (hn : ∀ z, g z ≠ 0) :
    ∃ L, Continuous L ∧ ∀ z, target (L z) = g z := by
  obtain ⟨L,hl,he⟩ := ChildLift.log_convex (convex_univ (𝕜 := ℝ)) (mem_univ (0:ℂ))
    hg.continuousOn (fun z _ => hn z)
  refine ⟨fun z => -(L z/kappa),((continuousOn_univ.mp hl).div_const _).neg,fun z => ?_⟩
  rw [target,neg_neg,turn,mul_div_cancel₀ _ kappa_size.2.2,he _ (mem_univ _)]

theorem target_lift_at (hg : Continuous g) (hn : ∀ z, g z ≠ 0) (he : target v = g u) :
    ∃ L, Continuous L ∧ (∀ z, target (L z) = g z) ∧ L u = v := by
  obtain ⟨L,hl,hh⟩ := target_lift hg hn
  obtain ⟨m,hm⟩ := target_diff (he.trans (hh u).symm)
  exact ⟨fun z => L z + m,hl.add continuous_const,
    fun z => (target_shift _ _).trans (hh z),hm.symm⟩

theorem target_deck (hg : Continuous g) (he : ∀ z, target (g z) = target z)
    (hu : g u = u) : LeftInverse id g := by
  have hh := Complex.isCoveringMap_exp.eq_of_comp_eq
    (continuous_const.mul hg.neg : Continuous (fun z => kappa * -g z))
    (continuous_const.mul continuous_id.neg : Continuous (fun z : ℂ => kappa * -z))
    (funext fun z => Subtype.ext (he z)) u (by simp [hu])
  intro z
  exact neg_injective (mul_left_cancel₀ kappa_size.2.2 (congrFun hh z))

theorem log_homeo (e : ℂ ≃ₜ ℂ) (h0 : e 0 = 0) :
    ∃ l : ℂ ≃ₜ ℂ, ∀ z, target (l z) = e (target z) := by
  obtain ⟨L,hl,hh⟩ := target_lift (e.continuous.comp target_cont)
    (fun z h => Complex.exp_ne_zero _ (e.injective (h.trans h0.symm)))
  have he : e.symm 0 = 0 := e.symm_apply_eq.mpr h0.symm
  obtain ⟨M,hm,hM,h₁⟩ := target_lift_at (e.symm.continuous.comp target_cont)
    (fun z h => Complex.exp_ne_zero _ (e.symm.injective (h.trans he.symm)))
    (u := L 0) (v := 0) (by simp [hh])
  have hi : LeftInverse M L := target_deck (hm.comp hl) (by intro z; simp [hM,hh]) h₁
  have hj : LeftInverse L M :=
    target_deck (hl.comp hm) (by intro z; simp [hh,hM]) (u := L 0) (by simp [h₁])
  exact ⟨⟨⟨L,M,hi,hj⟩,hl,hm⟩,hh⟩

end LeanLibrary.EscapePaths
