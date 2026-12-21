module

public import LeanLibrary.ComplexDynamics.EscapePaths.Joining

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

local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {ρ : ℝ} {L : ℂ × ℂ → ℂ}

variable {d B x₀ : ℝ} {length : ℕ → ℝ} {leftEnd rightEnd : ℝ → ℂ} {Z : ℕ → ℝ → ℂ → ℂ}

/-- One oriented transit from a far incoming section to the moving
support. Only the two ends are matched by equations. Interior points
are tested for escape, without evaluating G there. -/
structure EndPassage (D : Set ℂ) (G : ℕ → ℂ × ℂ → ℂ) (E : ℕ → ℂ → Set ℂ)
    (p : ℂ) (W : ℕ → J → ℂ → ℂ) (X : ℂ → ℂ) (c a : ℂ) (r ε : ℝ) (j : ℤ)
    (length : ℕ → ℝ) (Z : ℕ → ℝ → ℂ → ℂ) (q : J → ℂ) (C : ℕ → J → ℂ → ℂ) : Prop where
  tube : TrackTube a r length Z E
  small : ∀ᶠ n in atTop, ∀ x ∈ Icc 0 (length n), ∀ z ∈ closedBall a (2*r),
    ‖Z n x z - c‖ ≤ ε
  start : ∀ z ∈ ball a r, Tendsto (uncurry (fun n => Z n 0)) (nearby z) (𝓝 (slice X p j z))
  preimage : ∀ z ∈ ball a r, ∀ᶠ u in nearby z, G u.1 (u.2,Z u.1 0 u.2) = W u.1 0 u.2
  terminal : ∀ z ∈ ball a r, ∀ᶠ u in nearby z, Z u.1 (length u.1) u.2 = C u.1 0 u.2
  motion : TargetMotion E q C
  meets : Meets C W 1 0
  anchor : q 1 = target p
  outside : ∀ t, q t ∉ D

variable {j₀ : ℤ}

/-- The bound on the outgoing join follows by passing to the limit;
it requires no separate estimate on the limiting horn. -/
theorem EndPassage.close (h : EndPassage D G E p W X c a r ε j₀ length Z q C) :
    ‖q 0 - c‖ ≤ ε := by
  have hp := ((h.motion.near a).point 0).sub (tendsto_const_nhds (x := c))
  refine le_of_tendsto hp.norm ?_
  filter_upwards [h.terminal a (mem_ball_self h.tube.pos),tendsto_fst.eventually h.small,
    tendsto_fst.eventually (h.tube.growing.eventually (eventually_ge_atTop 0)),
    tendsto_snd.eventually (closedBall_mem_nhds a (show 0 < 2*r by linarith [h.tube.pos]))]
    with u he hs hd hu
  rw [← he]
  exact hs _ (right_mem_Icc.mpr hd) _ hu

def Passages (F : ℂ → ℂ) (D : Set ℂ) (G : ℕ → ℂ × ℂ → ℂ)
    (E : ℕ → ℂ → Set ℂ) (p : ℂ) (W : ℕ → J → ℂ → ℂ) : Prop :=
  ∀ {Y X c τ}, Inverse F D Y → RightInverse F D Y X c τ → c ∉ D →
    ∀ a : ℂ, ∀ r > 0, ∀ ε > 0, ∀ᶠ j : ℤ in atTop, ∀ m : ℤ,
      ∃ length Z q C, EndPassage D G E p W X c (a+m) r ε (j-m) length Z q C

theorem Passages.corridor (h : Passages F D G E p W) : Corridor F D G E p W := by
  intro Y X c τ i x hc a r hr δ hδ
  obtain ⟨B,hB⟩ := eventually_atTop.mp (h i x hc a r hr (δ*r/8) (by positivity))
  refine ⟨B,fun j hj m => ?_⟩
  obtain ⟨length,Z,q,C,e⟩ := hB j hj m
  refine ⟨q,C,stretch length Z,e.outside,e.anchor,e.close,e.motion,e.meets,
    e.tube.middle e.small,?_,?_,?_⟩
  · simpa only [stretch_zero] using e.start
  · simpa only [stretch_zero] using e.preimage
  · simpa only [stretch_one] using e.terminal

end LeanLibrary.EscapePaths
