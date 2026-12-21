module

public import LeanLibrary.ComplexDynamics.EscapePaths.ClosedReturn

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

theorem Transfer.closed_turns {v₀ : ℂ} (h : Transfer F D k (q 0) v₀ w c g Y X r τ)
    (s : Sheet F D) (p : BoundaryLoop D b) (hq : Continuous q) (he : q 1 = b 0)
    (hn : ∀ t, target (q t) ∉ D) (hu : ∀ t : ℝ, target (q 0+t) ∉ D)
    (hD : ClosedDeveloped F D (k+1) A) (ha : turn a = A (q 1))
    (hv : v₀ = A (q 0)) :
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
  obtain ⟨l,hl',hl0,hl1⟩ := hD.loop p (by rwa [← he]) n
  have hr : q 0 ∈ EscapePaths.high r := by change r < (q 0).im; linarith [h.high]
  have hw' := hD.return_end s h.branch (h.initial.trans hv) hr hu hq rfl hn n (hc n) (h0 n) (ht n)
  have hh : turn (l 1) = f n 1 := by rw [hl1,hw',he]
  obtain ⟨m,hM,hx⟩ := h₄.2 _ hh
  rw [he] at hx
  exact ⟨n,h₁,j n,m,l,h₂,hl',hl0,by rw [hM,dist_add_right]; exact h₃,hx⟩

/-- The loop may meet the boundary, even at its basepoint. -/
theorem BoundaryLoop.turns (p : BoundaryLoop D b) (s : Sheet F D) (d : DisksAt F D 1)
    (hd : IsJordanDomain D)
    (ht : ∃ H : ℝ, ∀ {k : ℕ} {u v : ℂ}, H ≤ u.im → v ∈ Fiber F D (target u) (k+1) →
      ∃ w c g Y X r τ, Transfer F D k u v w c g Y X r τ) :
    Turns F D b := by
  intro k a ha
  obtain ⟨H,hH⟩ := ht
  obtain ⟨R,hR⟩ := s.threshold
  let z := ↑(max H R + 1) * I
  have hz : z.im = max H R + 1 := by simp [z]
  have hi (w : ℂ) (hw : w.im = z.im) : target w ∉ D :=
    hR w (by change R < w.im; rw [hw,hz]; linarith [le_max_right H R])
  obtain ⟨hs,_⟩ := closed_log_space hd s.inside
  have hp : IsPathConnected (closedLog D) := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  obtain ⟨q,hq⟩ := hp.joinedIn z (hi z rfl) _ (p.outside 0)
  obtain ⟨A,hA,h0⟩ := s.closed_develop d hd (p.outside 0) ha
  have hu : H ≤ (q 0).im := by rw [q.source,hz]; linarith [le_max_left H R]
  obtain ⟨w,c,g,Y,X,r,τ,h⟩ := hH hu (hA.fiber _ (hq 0))
  obtain ⟨x,hx⟩ := h.closed_turns s p q.continuous q.target hq
    (fun t => hi _ (by simp [q.source])) hA (by rw [q.target,h0]) rfl
  exact ⟨x,c,X,hx⟩

end LeanLibrary.EscapePaths
