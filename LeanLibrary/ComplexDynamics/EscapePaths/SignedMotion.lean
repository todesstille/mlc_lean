module

public import LeanLibrary.ComplexDynamics.EscapePaths.LogMotion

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


theorem NearPath.offset (h : NearPath a q W) (hb : Tendsto (uncurry B) (nearby a) (𝓝 c))
    (ha : ∀ᶠ p in nearby a, AnalyticAt ℂ (B p.1) p.2) :
    NearPath a (fun t => q t + c) (fun n t z => W n t z + B n z) := by
  obtain ⟨ρ,hρ,hh⟩ := near_disk (ha.and h.joint_at)
  refine ⟨h.cont.add continuous_const,?_,⟨ρ,hρ,?_⟩,?_⟩
  · filter_upwards [h.hol,ha] with p hp hv t using (hp t).add hv
  · filter_upwards [hh] with n hn z hz
    exact (((hn _ hz.2).2 z.1).add
      ((hn _ hz.2).1.continuousAt.comp continuousAt_snd)).continuousWithinAt
  intro ε hε
  filter_upwards [h.limit _ (half_pos hε),hb.eventually (closedBall_mem_nhds _ (half_pos hε))]
    with p hp hv t
  have hh' : ‖B p.1 p.2 - c‖ ≤ ε/2 := by rw [← dist_eq_norm]; exact hv
  simp only [add_sub_add_comm]
  exact (norm_add_le _ _).trans (by linarith [hp t])

theorem NearPath.opposite (h : NearPath a q W) :
    NearPath a (fun t => -q (unitInterval.symm t))
      (fun n t z => -W n (unitInterval.symm t) z) := by
  obtain ⟨ρ,hρ,hh⟩ := h.joint
  refine ⟨(h.cont.comp (by fun_prop)).neg,h.hol.mono fun _ hp _ => (hp _).neg,⟨ρ,hρ,?_⟩,?_⟩
  · filter_upwards [hh] with n hn
    exact (hn.comp (s := (univ : Set J) ×ˢ ball a ρ) (f := fun z : J × ℂ => (unitInterval.symm z.1,z.2))
      (by fun_prop) (fun z hz => ⟨mem_univ _,hz.2⟩)).neg
  intro ε hε
  filter_upwards [h.limit _ hε] with p hp t
  rw [neg_sub_neg,norm_sub_rev]
  exact hp _

/-- The negative sector reverses the order on the path as well as
the logarithm. The lift still makes exactly one positive translation. -/
theorem signed_motion {s : ℂ} (hs : s = 1 ∨ s = -1)
    (h : ∀ a, NearPath a q C) (h1 : q 1 = q 0 + 1)
    (he : ∀ a, ∀ᶠ p in nearby a, C p.1 1 p.2 = C p.1 0 p.2 + 1)
    (hb : ∀ a, Tendsto (uncurry B) (nearby a) (𝓝 c))
    (ha : ∀ a, ∀ᶠ p in nearby a, AnalyticAt ℂ (B p.1) p.2)
    (hm : ∀ t, target (s * q t + c) ∉ D)
    (ho : ∀ a, ∀ᶠ p in nearby a, ∀ t, target (s * C p.1 t p.2 + B p.1 p.2) ∈ E p.1 p.2) :
    ∃ b W, BoundaryLoop D b ∧ LogMotion E b W ∧
      (∀ t, ∃ u, b t = s * q u + c ∧ ∀ n z, W n t z = s * C n u z + B n z) := by
  rcases hs with rfl|rfl
  · simp only [one_mul] at hm ho ⊢
    have H := fun a => (h a).offset (hb a) (ha a)
    have h₁ : q 1 + c = q 0 + c + 1 := by rw [h1]; ring
    refine ⟨_,_,⟨(H 0).cont,h₁,hm⟩,⟨H,h₁,?_,ho⟩,fun t => ⟨t,rfl,fun _ _ => rfl⟩⟩
    intro a
    filter_upwards [he a] with p hp
    rw [hp]; ring
  simp only [neg_one_mul] at hm ho ⊢
  have H := fun a => (h a).opposite.offset (hb a) (ha a)
  have h₁ : -q (unitInterval.symm 1) + c = -q (unitInterval.symm 0) + c + 1 := by
    simp only [unitInterval.symm_zero,unitInterval.symm_one,h1]; ring
  refine ⟨_,_,⟨(H 0).cont,h₁,fun _ => hm _⟩,⟨H,h₁,?_,?_⟩,
    fun t => ⟨unitInterval.symm t,rfl,fun _ _ => rfl⟩⟩
  · intro a
    filter_upwards [he a] with p hp
    simp only [unitInterval.symm_zero,unitInterval.symm_one,hp]; ring
  intro a
  filter_upwards [ho a] with p hp t using hp _

end LeanLibrary.EscapePaths
