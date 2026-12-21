module

public import LeanLibrary.ComplexDynamics.EscapePaths.LocalRetreat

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

theorem outgoing_path (ha : A₀ ≠ 0) (hR : 0 < R) : IsPathConnected (outgoingRegion A₀ R) := by
  let V := far R
  let w := reverseTime A₀
  have hn : V.Nonempty := ⟨↑(R+1),by simp [V,far]⟩
  have hw : ContinuousOn w V := by
    refine (continuousOn_const.mul continuousOn_id).inv₀ (fun z hz => mul_ne_zero ha ?_)
    change R < z.re at hz
    rintro rfl
    simp at hz
    linarith
  have he : w '' V = outgoingRegion A₀ R := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      change R < (reverseTime A₀ (reverseTime A₀ y)).re
      rw [time_dual ha]; exact hy
    exact fun hz => ⟨w z,hz,time_dual ha z⟩
  rw [← he]
  exact ((far_convex R).isPathConnected hn).image' hw

theorem Retreat.reference (h : Retreat F D K A₀ R g) (hu : u ∈ outgoingRegion A₀ R)
    (hv : F u ∈ outgoingRegion A₀ R) :
    ∃ Z, Reference F D K Z ∧ Z 0 0 = u := by
  obtain ⟨q,hq⟩ := (outgoing_path h.coeff h.pos).joinedIn _ hu _ hv
  let Z (n : ℕ) := g^[n] ∘ q
  have hi (n : ℕ) (t : J) : Z n t ∈ outgoingRegion A₀ R := h.maps.iterate n (hq t)
  have he (n : ℕ) (t : J) : F (Z (n+1) t) = Z n t := by
    rw [show Z (n+1) t = g (Z n t) from iterate_succ_apply' g n _,h.right _ (hi _ _)]
  have hs (n : ℕ) : F (Z n 0) = Z n 1 := by
    cases n with
    | zero => simp [Z]
    | succ n =>
      rw [he]
      simp only [Z,comp_apply,q.source,q.target,iterate_succ_apply,h.left _ hu]
  refine ⟨Z,⟨?_,fun t => h.clear (hi 0 t),fun n t => h.within (hi _ _),he,hs,?_⟩,q.source⟩
  · intro n
    induction n with
    | zero => exact q.continuous
    | succ n ih =>
      have heq : Z (n+1) = g ∘ Z n := funext fun _ => iterate_succ_apply' _ _ _
      rw [heq]
      exact h.continuous.comp_continuous ih (hi n)
  · simpa only [Z,comp_apply,q.source] using h.limit hu

end LeanLibrary.EscapePaths
