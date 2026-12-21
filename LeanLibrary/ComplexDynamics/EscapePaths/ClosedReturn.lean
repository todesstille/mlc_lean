module

public import LeanLibrary.ComplexDynamics.EscapePaths.ClosedDevelop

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

theorem ClosedDeveloped.loop (h : ClosedDeveloped F D k X) (p : BoundaryLoop D b)
    (ha : turn a = X (b 0)) (n : ℕ) :
    ∃ f, MarkedPath F D k f (repeatTarget b n) ∧ f 0 = a ∧ turn (f 1) = X (b 0 + n) := by
  have hc := wind_cont p.cont p.shift n
  have hm (t : J) : wind b n t ∈ closedLog D := p.repeated n t
  have ht := h.cont.comp_continuous hc hm
  have hw (t : J) : X (wind b n t) ≠ 0 := by
    intro he
    have H := (h.fiber _ (hm t)).2
    rw [he] at H
    cases k with
    | zero => exact Complex.exp_ne_zero _ H.symm
    | succ k => rw [advance,zero_mul] at H; exact Complex.exp_ne_zero _ H.symm
  obtain ⟨f,hf,h0,he⟩ := phase_path ht hw (a := a) (by simpa using ha)
  refine ⟨f,⟨hf,p.repeated n,?_⟩,h0,?_⟩
  · intro t; rw [he,comp_apply]; exact h.fiber _ (hm t)
  · simpa using he 1

theorem ClosedDeveloped.return_end (h : ClosedDeveloped F D (k+1) X) (s : Sheet F D)
    (hg : Branch F D k g r) (ha : g u = X u) (hr : u ∈ EscapePaths.high r)
    (hu : ∀ t : ℝ, target (u+t) ∉ D)
    (hq : Continuous q) (h0 : q 0 = u) (hn : ∀ t, target (q t) ∉ D)
    (n : ℕ) (hf : Continuous f) (hb : f 0 = g (u+n))
    (ht : ∀ t, f t ∈ Fiber F D (target (q t)) (k+1)) :
    f 1 = X (q 1+n) := by
  have hc : Continuous (fun t => q t + n) := hq.add continuous_const
  have hm (t : J) : q t + n ∈ closedLog D := by
    change target (q t+n) ∉ D
    rw [target_nat]; exact hn t
  have hh : g (u+n) = X (u+n) := by
    have hc' : Continuous (fun t : ℝ => u+t) := continuous_const.add continuous_ofReal
    have hm' (t : ℝ) : u+t ∈ EscapePaths.high r := by simpa [EscapePaths.high] using hr
    have h₀ (t : ℝ) : u+t ∈ closedLog D := hu t
    have he := s.agree (hg.hol.continuousOn.comp_continuous hc' hm')
      (h.cont.comp_continuous hc' h₀) hu (fun t => hg.sol _ (hm' t))
      (fun t => h.fiber _ (h₀ t)) (a := 0) (by simp [ha])
    simpa using congrFun he n
  have H := s.agree hf (h.cont.comp_continuous hc hm) hn ht
    (fun t => by rw [← target_nat (q t) n]; exact h.fiber _ (hm t))
    (a := 0) (by simpa [hb,h0] using hh)
  exact congrFun H 1

end LeanLibrary.EscapePaths
