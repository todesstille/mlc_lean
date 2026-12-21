module

public import LeanLibrary.ComplexDynamics.EscapePaths.Ascend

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

/-- The selected number of turns can be required to exceed any given
bound. The limiting exit and its local logarithm are fixed first. -/
structure TurnChoice (F : ℂ → ℂ) (D : Set ℂ) (k : ℕ) (b : J → ℂ) (a w c : ℂ)
    (X : ℂ → ℂ) : Prop where
  exit : Exit F D k (turn w)
  last : phaseMark F k w = c
  extendsRight : ∃ Y τ, Inverse F D Y ∧ RightInverse F D Y X c τ
  select : ∀ R > 0, ∀ B : ℤ, ∀ N : ℕ, ∃ n ≥ N, ∃ (j m : ℤ) (f : J → ℂ),
    B ≤ j ∧ MarkedPath F D (k+1) f (repeatTarget b n) ∧ f 0 = a ∧
    dist (f 1) (w+m) < R ∧ phaseMark F k (f 1) = slice X (b 0) (j-m) (f 1)

theorem Transfer.turns {v₀ : ℂ} (h : Transfer F D k (q 0) v₀ w c g Y X r τ)
    (s : Sheet F D) (p : Loop D b) (hq : Continuous q) (he : q 1 = b 0)
    (hn : ∀ t, target (q t) ∉ closure D) (hu : ∀ t : ℝ, target (q 0+t) ∉ closure D)
    (hD : Developed F D (k+1) (q 0) A) (ha : turn a = A (q 1))
    (hv : v₀ = A (q 0)) (hb : q 1 ∈ outer D (q 0)) :
    ∃ z, TurnChoice F D k b a z c X := by
  have hw : Exit F D k w := ⟨h.short.1,by rw [h.short.2]; exact h.outside⟩
  obtain ⟨L,ρ,hl⟩ := local_log (hw.param s)
  have hz : turn (-L w) = w := hl.right w (mem_closedBall_self hl.pos.le)
  obtain ⟨j,f,u',hj,hf,hc,h0,ht,hm⟩ :=
    h.endpoints hl hq rfl (fun t hz => hn t (subset_closure hz))
  refine ⟨-L w,⟨by rw [hz]; exact hw,by rw [phaseMark,comp_apply,hz]; exact h.short.2,
    ⟨Y,τ,h.inverse,h.extension⟩,?_⟩⟩
  intro R hR B N
  obtain ⟨n,h₁,h₂,h₃,h₄⟩ := ((eventually_ge_atTop N).and
    ((hj.eventually (eventually_ge_atTop B)).and ((Metric.tendsto_nhds.mp hf R hR).and hm))).exists
  obtain ⟨l,hl',hl0,hl1⟩ := hD.loop p (by rw [← he]; exact hb) (by rwa [← he]) n
  have hr : q 0 ∈ EscapePaths.high r := by change r < (q 0).im; linarith [h.high]
  have hw' := hD.return_end s h.branch (h.initial.trans hv) hr hu hq rfl hn n (hc n) (h0 n) (ht n)
  have hh : turn (l 1) = f n 1 := by rw [hl1,hw',he]
  obtain ⟨m,hM,hx⟩ := h₄.2 _ hh
  rw [he] at hx
  exact ⟨n,h₁,j n,m,l,h₂,hl',hl0,by rw [hM,dist_add_right]; exact h₃,hx⟩

end LeanLibrary.EscapePaths
