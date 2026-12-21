module

public import LeanLibrary.ComplexDynamics.EscapePaths.BoundaryTurns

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

theorem jordan_full (h : IsJordanDomain D) (h0 : (0:ℂ) ∈ D) : NoPuncture D := by
  obtain ⟨e,_,he⟩ := jordan_ball h h0
  have hh : interior (closure D) = D := by
    rw [← he,← e.image_closure,closure_ball _ one_ne_zero,← e.image_interior,
      interior_closedBall _ one_ne_zero]
  intro z hz
  have hc : z ∈ closure D :=
    mem_closure_iff_nhds.mpr fun U hU => by
      obtain ⟨w,hw,hm⟩ := ((eventually_mem_set.mpr
        (mem_nhdsWithin_of_mem_nhds hU : U ∈ 𝓝[≠] z)).and (eventually_mem_set.mpr hz)).exists
      exact ⟨w,hw,hm⟩
  rw [← hh,mem_interior_iff_mem_nhds]
  filter_upwards [eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr hz)] with w hw
  rcases eq_or_ne w z with rfl|hne
  · exact hc
  exact subset_closure (hw hne)

theorem EndCharts.turns (h : EndCharts F D) (s : Sheet F D) (d : DisksAt F D 1)
    (hd : IsJordanDomain D) (p : BoundaryLoop D b) : Turns F D b := by
  apply p.turns s d hd
  apply s.transfer d (jordan_full hd s.inside)
  · intro Y hi
    obtain ⟨X,c,r,hc,hx⟩ := h hi
    exact ⟨c,hc,hx.lands⟩
  intro Y c hi hl
  obtain ⟨X,w,r,_,hx⟩ := h hi
  rw [tendsto_nhds_unique (hl.shift_limit 0) (hx.lands.shift_limit 0)]
  exact ⟨X,r,hx⟩

end LeanLibrary.EscapePaths
