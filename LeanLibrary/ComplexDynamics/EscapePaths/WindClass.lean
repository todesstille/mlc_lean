module

public import LeanLibrary.ComplexDynamics.EscapePaths.LogJoin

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

variable {x y : ℕ → ℂ → ℂ}

theorem JoinedNear.logarithm (h : JoinedNear a E S (target u) (target v) x y)
    (hs : S ⊆ regular_values) :
    ∃ m : ℤ, JoinedLog a E S u (v+m) x y := by
  obtain ⟨q,C,hq,hm,h0,h1,he⟩ := h
  obtain ⟨b,hb,hb₀,hb'⟩ := phase_path hq.cont (fun t => (hs (hm t)).1)
    (a := -u) h0.symm
  have hh (t) : target (-b t) = q t := by simp [target,hb']
  obtain ⟨m,hm'⟩ := target_diff ((hh 1).trans h1)
  exact ⟨m,fun t => -b t,C,hb.neg,
    (show target ∘ (fun t => -b t) = q from funext hh).symm ▸ hq,
    fun t => by rw [hh]; exact hm t,
    by simp [hb₀],hm',he⟩

theorem JoinedLog.turns (h : JoinedLog a E S p (p+1) x x) (m : ℤ) :
    JoinedLog a E S p (p+m) x x := by
  have hp (n : ℕ) : JoinedLog a E S p (p+n) x x := by
    induction n with
    | zero =>
      have hh := h.trans h.symm
      simpa using hh
    | succ n ih =>
      have hh := h.shift (n:ℤ)
      push_cast at hh
      rw [show p+1+(n:ℂ) = p+↑(n+1 : ℕ) by push_cast; ring] at hh
      exact ih.trans hh
  rcases le_total 0 m with hm|hm
  · have hh := hp m.toNat
    rwa [← Int.cast_natCast,Int.toNat_of_nonneg hm] at hh
  have hh := (hp (-m).toNat).symm.shift m
  rw [show p+↑(-m).toNat+(m:ℂ) = p by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ -m),Int.cast_neg]; ring] at hh
  exact hh

theorem BoundaryLoop.winds (h : BoundaryLoop D b) (hs : Exterior F D S)
    (hw : TargetMotion E (target ∘ b) W) (hm : Meets W W 0 1) (a : ℂ) :
    JoinedLog a E S (b 0) (b 0+1) (tipOf W 0) (tipOf W 0) := by
  refine ⟨b,W,h.cont,hw.near a,fun t => hs.beyond (h.outside _),rfl,h.shift,?_⟩
  filter_upwards [hw.external a,hm.near a] with p hp he using ⟨rfl,he.symm,hp⟩

theorem any_class {z : ℕ → ℂ → ℂ} (hs : S ⊆ regular_values)
    (h : JoinedLog a E S p (p+1) z z)
    (hx : JoinedNear a E S (target u) (target p) x z)
    (hy : JoinedNear a E S (target v) (target p) y z) :
    JoinedLog a E S u v x y := by
  obtain ⟨i,hi⟩ := hx.logarithm hs
  obtain ⟨j,hj⟩ := hy.logarithm hs
  have hh := (h.turns (j-i)).shift i
  rw [show p+↑(j-i)+(i:ℂ) = p+j by push_cast; ring] at hh
  exact (hi.trans hh).trans hj.symm

end LeanLibrary.EscapePaths
