module

public import LeanLibrary.ComplexDynamics.EscapePaths.WindingRoute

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

theorem Transfer.connected_turns {v₀ : ℂ} (h : Transfer F D k (q 0) v₀ w c g Y X r τ)
    (s : Sheet F D) (p : BoundaryLoop D b) (hq : Continuous q) (he : q 1 = b 0)
    (hn : ∀ t, target (q t) ∉ D)
    (d : DisksAt F D 1) (hd : IsPreconnected D)
    (ha : turn a ∈ Fiber F D (target (b 0)) (k+1))
    (hD : JoinedIn (RouteSet F D (k+1)) (b 0,turn a) (q 0,v₀)) :
    ∃ z, TurnChoice F D k b a z c X := by
  have hw : Exit F D k w := ⟨h.short.1,by rw [h.short.2]; exact h.outside⟩
  obtain ⟨L,ρ,hl⟩ := local_log (hw.param s)
  have hz : turn (-L w) = w := hl.right w (mem_closedBall_self hl.pos.le)
  obtain ⟨j,f,u',hj,hf,hc,h0,ht,hm⟩ :=
    h.endpoints hl hq rfl hn
  refine ⟨-L w,⟨by rw [hz]; exact hw,by rw [phaseMark,comp_apply,hz]; exact h.short.2,
    ⟨Y,τ,h.inverse,h.extension⟩,?_⟩⟩
  intro R hR B N
  obtain ⟨n,h₁,h₂,h₃,h₄⟩ := ((eventually_ge_atTop N).and
    ((hj.eventually (eventually_ge_atTop B)).and ((Metric.tendsto_nhds.mp hf R hR).and hm))).exists
  have hr : q 0 ∈ EscapePaths.high r := by change r < (q 0).im; linarith [h.high]
  rw [← h.initial] at hD
  obtain ⟨l,hl',hl0,hh⟩ := s.winding_route d hd p ha hq he hn h.branch hr hD n
    (hc n) (h0 n) (ht n)
  obtain ⟨m,hM,hx⟩ := h₄.2 _ hh
  rw [he] at hx
  exact ⟨n,h₁,j n,m,l,h₂,hl',hl0,by rw [hM,dist_add_right]; exact h₃,hx⟩


theorem BoundaryLoop.connected_turns (p : BoundaryLoop D b) (s : Sheet F D) (d : DisksAt F D 1)
    (hd : IsPreconnected D)
    (ht : ∃ H : ℝ, ∀ {k : ℕ} {u v : ℂ}, H ≤ u.im → v ∈ Fiber F D (target u) (k+1) →
      ∃ w c g Y X r τ, Transfer F D k u v w c g Y X r τ) :
    Turns F D b := by
  intro k a ha
  obtain ⟨H,hH⟩ := ht
  have hp := s.op.isConnected_iff_isPathConnected.mp ⟨⟨_,s.inside⟩,hd⟩
  obtain ⟨q,hq,hu,he,hn,_⟩ := p.ascent hp s.inside H
  obtain ⟨v,hv,hD⟩ := s.climb d hq hn (v := turn a) (k := k+1) (by rwa [he])
  obtain ⟨w,c,g,Y,X,r,τ,h⟩ := hH hu hv
  rw [he] at hD
  obtain ⟨z,hz⟩ := h.connected_turns s p hq he hn d hd ha hD
  exact ⟨z,c,X,hz⟩

end LeanLibrary.EscapePaths
