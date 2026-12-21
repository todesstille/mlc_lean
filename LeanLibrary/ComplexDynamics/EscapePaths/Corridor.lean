module

public import LeanLibrary.ComplexDynamics.EscapePaths.WindMotion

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

/-- The geometric input of §4.2, stated entirely in the dynamical
plane. It has no reference to critical orbit length, solutions in the
parameter plane, or diameters. Only the first slice is read by G.
B is uniform in the integer shift m of the parameter disk. -/
def Corridor (F : ℂ → ℂ) (D : Set ℂ) (G : ℕ → ℂ × ℂ → ℂ)
    (E : ℕ → ℂ → Set ℂ) (p : ℂ) (W : ℕ → J → ℂ → ℂ) : Prop :=
  ∀ {Y X c τ}, Inverse F D Y → RightInverse F D Y X c τ → c ∉ D →
    ∀ a : ℂ, ∀ R > 0, ∀ δ > 0, ∃ B : ℤ, ∀ j ≥ B, ∀ m : ℤ,
      ∃ (q : J → ℂ) (C H : ℕ → J → ℂ → ℂ),
        (∀ t, q t ∉ D) ∧ q 1 = target p ∧ ‖q 0 - c‖ ≤ δ*R/8 ∧
        TargetMotion E q C ∧ Meets C W 1 0 ∧ Middle E (a+m) c R δ H ∧
        (∀ z ∈ ball (a+m) R,
          Tendsto (uncurry (fun n => H n 0)) (atTop ×ˢ 𝓝 z)
            (𝓝 (slice X p (j-m) z))) ∧
        (∀ z ∈ ball (a+m) R, ∀ᶠ u in (atTop : Filter ℕ) ×ˢ 𝓝 z,
          G u.1 (u.2,H u.1 0 u.2) = W u.1 0 u.2) ∧
        ∀ z ∈ ball (a+m) R, ∀ᶠ u in (atTop : Filter ℕ) ×ˢ 𝓝 z,
          H u.1 1 u.2 = C u.1 0 u.2

/-- A realized marked endpoint of a finite path in the parameter
plane. Uniqueness is local on a fixed disk for all sufficiently late
members of the family. -/
structure Realizes (G : ℕ → ℂ × ℂ → ℂ) (W : ℕ → J → ℂ → ℂ)
    (k : ℕ) (a : ℂ) (x : ℕ → ℂ) : Prop where
  limit : Tendsto x atTop (𝓝 a)
  eqn : ∀ᶠ n in atTop, moved G k n (x n) = W n 0 (x n)
  unique : ∃ r > 0, ∀ᶠ n in atTop, ∀ z ∈ closedBall a r,
    moved G k n z = W n 0 z → z = x n

theorem Realizes.exact {x y : ℕ → ℂ} (h : Realizes G W k a x)
    (hy : Tendsto y atTop (𝓝 a)) (he : ∀ᶠ n in atTop, moved G k n (y n) = W n 0 (y n)) :
    y =ᶠ[atTop] x := by
  obtain ⟨r,hr,h₀⟩ := h.unique
  filter_upwards [h₀,he,hy.eventually (closedBall_mem_nhds _ hr)] with n hn hm ht using hn _ ht hm

theorem Realizes.change {x : ℕ → ℂ} (h : Realizes G C k a x)
    (he : Meets C W 0 0) : Realizes G W k a x := by
  obtain ⟨r,hr,hu⟩ := h.unique
  have hh := he _ (isCompact_closedBall a r)
  refine ⟨h.limit,?_,r,hr,?_⟩
  · filter_upwards [h.eqn,hh,h.limit.eventually (closedBall_mem_nhds _ hr)] with n hn hm ht using
      hn.trans (hm ht)
  · filter_upwards [hu,hh] with n hn hm z hz ha using hn _ hz (ha.trans (hm hz).symm)

end LeanLibrary.EscapePaths
