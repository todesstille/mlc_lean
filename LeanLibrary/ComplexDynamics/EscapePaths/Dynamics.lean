module

public import LeanLibrary.ComplexDynamics.EscapePaths.Subsequence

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

open LeanLibrary.SatelliteCrossing LeanLibrary.RotationSheets LeanLibrary.BlockWindow
variable {Pₙ : ℕ → ℂ → ℂ}

/-- Local data at a root. Neither a parameter path nor an exit length
is part of these hypotheses. -/
def Launch (D : Set ℂ) (G : ℕ → ℂ × ℂ → ℂ) (E : ℕ → ℂ → Set ℂ)
    (W : ℕ → J → ℂ → ℂ) (a : ℂ) : Prop :=
  ∃ U V b C l, PassageLimit a U V G ∧ Outgoing a U b C ∧ InTransit a V D G ∧
    DeepRead D G E a ∧ ReturnTo a D G E C W l ∧ ∀ t, b t ∈ V

theorem Launch.free (h : Launch D G E W a) :
    ∃ M ⊆ D, IsCompact M ∧ ∃ k, ∀ᶠ n in atTop, ∃ w, FreeEnd G E W a k M n w := by
  obtain ⟨_,_,_,_,l,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  obtain ⟨M,hm,hc,N,hN⟩ := h₁.arm h₂ h₃ h₄ h₅ h₆
  exact ⟨M,hm,hc,N+l,eventually_atTop.2 ⟨_,hN⟩⟩

/-- Limit and perturbation data for a sequence in the final rotation
coordinate. No uniform bound on the number of preparatory turns is needed. -/
def Model (Pₙ : ℕ → ℂ → ℂ) : Prop :=
  ∃ F D G E b W, Sheet F D ∧ DisksAt F D 1 ∧ Loop D b ∧ Turns F D b ∧
    Support F D G E b W ∧ Launch D G E W (-1) ∧ Launch D G E W 1 ∧ Physical E Pₙ

theorem Model.crossing (h : Model Pₙ) :
    ∃ R ≥ 2, ∀ᶠ n in atTop, Crossing (Pₙ n) R := by
  obtain ⟨_,_,_,_,_,_,s,d,p,ht,hs,hl,hr,hp⟩ := h
  obtain ⟨_,hk,hc,_,hf⟩ := hl.free
  obtain ⟨_,hm,hc',_,hg⟩ := hr.free
  exact hs.uniform s d p ht hp hc hk hc' hm hf hg

theorem first_model (p : Loop lowerDomain b) (h : Support lower lowerDomain G E b W)
    (hl : Launch lowerDomain G E W (-1)) (hr : Launch lowerDomain G E W 1)
    (hp : Physical E Pₙ) : Model Pₙ :=
  ⟨_,_,_,_,_,_,lower_sheet,lower_disks,p,fun ha => first_turns p ha,h,hl,hr,hp⟩

end LeanLibrary.EscapePaths
