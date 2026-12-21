module

public import LeanLibrary.ComplexDynamics.EscapePaths.Wind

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

open TauCeti

def repeatTarget (q : J → ℂ) (n : ℕ) := target ∘ wind q n

/-- A winding-one loop, written in the logarithmic plane. -/
structure Loop (D : Set ℂ) (q : J → ℂ) : Prop where
  cont : Continuous q
  shift : q 1 = q 0 + 1
  outside : ∀ t, target (q t) ∉ closure D

structure BoundaryLoop (D : Set ℂ) (b : J → ℂ) : Prop where
  cont : Continuous b
  shift : b 1 = b 0 + 1
  outside : ∀ t, target (b t) ∉ D

theorem Loop.boundary (p : Loop D b) : BoundaryLoop D b :=
  ⟨p.cont,p.shift,fun t hz => p.outside t (subset_closure hz)⟩

theorem BoundaryLoop.repeated (p : BoundaryLoop D b) (n : ℕ) (t : J) :
    repeatTarget b n t ∉ D := by
  rw [repeatTarget,comp_apply,wind_target]; exact p.outside _

theorem Loop.strict (h : Loop D q) (n : ℕ) (t : J) : repeatTarget q n t ∉ closure D := by
  rw [repeatTarget,comp_apply,wind_target]; exact h.outside _

theorem Developed.loop (h : Developed F D k u X) (p : Loop D b) (hu : b 0 ∈ outer D u)
    (ha : turn a = X (b 0)) (n : ℕ) :
    ∃ f, MarkedPath F D k f (repeatTarget b n) ∧ f 0 = a ∧ turn (f 1) = X (b 0 + n) := by
  have hc := wind_cont p.cont p.shift n
  have hm := outer_reach hc (p.strict n) (t := 0) (u := u) (by rwa [wind_zero])
  have ht := h.cont.comp_continuous hc hm
  have hw (t : J) : X (wind b n t) ≠ 0 := by
    intro he
    have H := (h.fiber _ (hm t)).2
    rw [he] at H
    cases k with
    | zero => exact Complex.exp_ne_zero _ H.symm
    | succ k => rw [advance,zero_mul] at H; exact Complex.exp_ne_zero _ H.symm
  obtain ⟨f,hf,h0,he⟩ := phase_path ht hw (a := a) (by simpa using ha)
  refine ⟨f,⟨hf,fun t hz => p.strict n t (subset_closure hz),?_⟩,h0,?_⟩
  · intro t; rw [he,comp_apply]; exact h.fiber _ (hm t)
  · simpa using he 1

theorem Sheet.ascend (s : Sheet F D) (d : DisksAt F D 1) (hd : IsPreconnected D)
    (hq : Continuous q) (hn : ∀ t, target (q t) ∉ closure D)
    (ha : turn a ∈ Fiber F D (target (q 1)) k) :
    ∃ X, Developed F D k (q 0) X ∧ turn a = X (q 1) ∧
      ∀ t, q t ∈ outer D (q 0) := by
  obtain ⟨X,h,h0⟩ := s.develop d hd (hn 1) ha
  have hm := outer_reach hq hn (t := 1) (u := q 1) (mem_connectedComponentIn (hn 1))
  have hr : outer D (q 1) = outer D (q 0) := connectedComponentIn_eq (hm 0)
  refine ⟨X,⟨?_,?_⟩,h0.symm,?_⟩
  · rw [← hr]; exact h.cont
  · rw [← hr]; exact h.fiber
  · rw [← hr]; exact hm

end LeanLibrary.EscapePaths
