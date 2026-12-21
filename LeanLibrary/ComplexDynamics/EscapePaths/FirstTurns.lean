module

public import LeanLibrary.ComplexDynamics.EscapePaths.TurnChoice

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

open scoped ComplexConjugate

theorem lower_connected : IsPreconnected lowerDomain := by
  have he : lowerDomain = (conj : ℂ → ℂ) '' firstDomain := by
    ext z
    constructor
    · exact fun hz => ⟨conj z,hz,conj_conj z⟩
    · rintro ⟨w,hw,rfl⟩
      change conj (conj w) ∈ firstDomain
      rwa [conj_conj]
  rw [he]
  exact isPreconnected_connectedComponentIn.image _ continuous_conj.continuousOn

theorem Loop.turns (p : Loop D b) (s : Sheet F D) (d : DisksAt F D 1)
    (hd : IsPreconnected D)
    (ht : ∃ H : ℝ, ∀ {k : ℕ} {u v : ℂ}, H ≤ u.im → v ∈ Fiber F D (target u) (k+1) →
      ∃ w c g Y X r τ, Transfer F D k u v w c g Y X r τ)
    (ha : turn a ∈ Fiber F D (target (b 0)) (k+1)) :
    ∃ w c X, TurnChoice F D k b a w c X := by
  obtain ⟨H,hH⟩ := ht
  have hp := s.op.isConnected_iff_isPathConnected.mp ⟨⟨_,s.inside⟩,hd⟩
  obtain ⟨q,hq,hu,he,hn,hs⟩ := p.ascent hp s.inside H
  obtain ⟨A,hA,h0,hm⟩ := s.ascend d hd hq hn (by rw [he]; exact ha)
  obtain ⟨w,c,g,Y,X,r,τ,h⟩ := hH hu (hA.fiber _ (hm 0))
  obtain ⟨z,hz⟩ := h.turns s p hq he hn hs hA h0 rfl (hm 1)
  exact ⟨z,c,X,hz⟩

theorem first_turns (p : Loop lowerDomain b)
    (ha : turn a ∈ Fiber lower lowerDomain (target (b 0)) (k+1)) :
    ∃ w c X, TurnChoice lower lowerDomain k b a w c X :=
  p.turns lower_sheet lower_disks lower_connected first_transfer ha

end LeanLibrary.EscapePaths
