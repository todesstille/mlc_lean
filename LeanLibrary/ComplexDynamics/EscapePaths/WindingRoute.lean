module

public import LeanLibrary.ComplexDynamics.EscapePaths.HighRoute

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

local instance : ContractibleSpace J := (convex_Icc (0:ℝ) 1).contractibleSpace
  ⟨0,left_mem_Icc.mpr zero_le_one⟩


/-- The selected lift after n turns agrees with the lift obtained by
going up first, translating in the upper half-plane and coming back. -/
theorem Sheet.winding_route (s : Sheet F D) (d : DisksAt F D 1) (hd : IsPreconnected D)
    (p : BoundaryLoop D b) (ha : turn a ∈ Fiber F D (target (b 0)) (k+1))
    (hq : Continuous q) (he : q 1 = b 0) (hn : ∀ t, target (q t) ∉ D)
    (hg : Branch F D k g r) (hr : q 0 ∈ EscapePaths.high r)
    (hD : JoinedIn (RouteSet F D (k+1)) (b 0,turn a) (q 0,g (q 0)))
    (n : ℕ) (hf : Continuous f) (hb : f 0 = g (q 0+n))
    (ht : ∀ t, f t ∈ Fiber F D (target (q t)) (k+1)) :
    ∃ l, MarkedPath F D (k+1) l (repeatTarget b n) ∧ l 0 = a ∧ turn (l 1) = f 1 := by
  have hc := wind_cont p.cont p.shift n
  have hm (t : J) : target (wind b n t) ∉ D := p.repeated n t
  obtain ⟨P,hP,h0,hf'⟩ := s.route d hc hm (v := turn a) (by simpa using ha)
  have he₁ : JoinedIn (RouteSet F D (k+1)) (b 0,turn a) (b 0+n,P 1) := by
    simpa [h0] using in_route hc hP hm hf' 0 1
  have he₂ : JoinedIn (RouteSet F D (k+1)) (q 0,g (q 0)) (q 0+n,g (q 0+n)) := by
    have hc' : Continuous (fun t : ℝ => q 0+t) := continuous_const.add continuous_ofReal
    have hm' (t : ℝ) : q 0+t ∈ EscapePaths.high r := by simpa [EscapePaths.high] using hr
    simpa using in_route hc' (hg.hol.continuousOn.comp_continuous hc' hm')
      (fun t => hg.outside _ (hm' t))
      (fun t => hg.sol _ (hm' t)) 0 n
  have he₃ : JoinedIn (RouteSet F D (k+1)) (q 0+n,g (q 0+n)) (b 0+n,f 1) := by
    have hc' : Continuous (fun t => q t + n) := hq.add continuous_const
    simpa [hb,he] using in_route hc' hf (fun t => by rw [target_nat]; exact hn t)
      (fun t => by rw [target_nat]; exact ht t) 0 1
  have hend := s.route_eq d hd (he₁.symm.trans (hD.trans (he₂.trans he₃)))
  have hw (t : J) : P t ≠ 0 :=
    (show Exit F D (k+1) (P t) from ⟨(hf' t).1,by rw [(hf' t).2]; exact hm t⟩).param s
  obtain ⟨l,hl,hl0,hle⟩ := phase_path hP hw (a := a) h0.symm
  exact ⟨l,⟨hl,hm,fun t => by rw [hle]; exact hf' t⟩,hl0,(hle 1).trans hend⟩

end LeanLibrary.EscapePaths
