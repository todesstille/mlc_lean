module

public import LeanLibrary.ComplexDynamics.EscapePaths.InletWing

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


open LeanLibrary.OutgoingRigidity
variable {s z A₀ : ℂ} {L : ℝ}

variable {Z : ℂ → ℂ}

variable {η₀ : ℂ} {m₁ : ℤ}


structure FullBranch (F : ℂ → ℂ) (D : Set ℂ) (U A B : ℂ → ℂ) (η₀ : ℂ) (r R : ℝ)
    (b : ℂ) : Prop where
  later : r < R
  outside : b ∉ D
  hol : AnalyticOnNhd ℂ B (wing η₀ R)
  inside : MapsTo B (wing η₀ R) D
  value : ∀ t ∈ wing η₀ R, F (B t) = U (t+1)
  limit : Tendsto B infinityInlet (𝓝 b)
  agree : EqOn B A (quadrant η₀ r ∩ wing η₀ R)

theorem side_mono (h : r ≤ R) : side η₀ R ⊆ side η₀ r :=
  fun _ hz => h.trans_lt hz

theorem wing_mono (h : r ≤ R) : wing η₀ R ⊆ wing η₀ r :=
  union_subset_union (fun _ hz => h.trans_lt hz)
    (inter_subset_inter Subset.rfl (side_mono h))

theorem quadrant_point (hs : η₀ = 1 ∨ η₀ = -1) (hr : 0 ≤ R) :
    (far R ∩ quadrant η₀ R).Nonempty := by
  refine ⟨(R+1:ℝ) + η₀*((R+1:ℝ)*I),?_⟩
  rcases hs with rfl|rfl <;> simp [far,quadrant,side,inlet] <;> linarith

theorem overlap_connected (hs : η₀ = 1 ∨ η₀ = -1) (hr : 0 ≤ r) (h : r ≤ R) :
    IsPreconnected (quadrant η₀ r ∩ wing η₀ R) := by
  rw [wing,inter_union_distrib_left]
  obtain ⟨u,hu,hu'⟩ := quadrant_point hs (hr.trans h)
  have he : u ∈ quadrant η₀ r := ⟨hu'.1,side_mono h hu'.2⟩
  exact ((quadrant_convex _ _).inter (far_convex _)).isPreconnected.union u
    ⟨he,hu⟩ ⟨he,hu'⟩ ((quadrant_convex _ _).inter (quadrant_convex _ _)).isPreconnected

theorem PassageCharts.clock_wing (h : PassageCharts F D Y U L A₀) (hU : InletDecay U)
    (hs : η₀ = 1 ∨ η₀ = -1) (r : ℝ) (hr : 0 ≤ r) (T : ℝ) (hd : 0 < δ) :
    ∃ R > r, AnalyticOnNhd ℂ (nextLog A₀ U) (wing η₀ R) ∧
      MapsTo (nextLog A₀ U) (wing η₀ R) (side (-1) T) ∧
      (∀ t ∈ wing η₀ R, target (nextLog A₀ U t) = U (t+1)) ∧
      MapsTo U (wing η₀ R) (ball 0 δ) := by
  obtain ⟨R,hR,hh⟩ := wing_at hs ((inlet_next.eventually (h.clock hU T)).and
    (hU.zero.eventually (ball_mem_nhds _ hd))) r
  refine ⟨R,hR,fun t ht => ((hh t ht).1.1).comp (f := fun t => t+1)
    (analyticAt_id.fun_add analyticAt_const),?_,?_,fun _ ht => (hh _ ht).2⟩
  · intro t ht
    change T < (-1 * inletLog A₀ (U (t+1))).im
    rw [neg_one_mul,neg_im]
    linarith [(hh t ht).1.2]
  intro t ht
  have ht' := wing_inlet (hr.trans hR.le) ht
  exact inletLog_right h.drift.1 (h.omits _ (by simpa using inlet_succ ht' 1))

end LeanLibrary.EscapePaths
