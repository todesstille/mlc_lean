module

public import LeanLibrary.ComplexDynamics.EscapePaths.ConnectedTurns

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


theorem closed_no_holes (h : IsClosed K) : NoPuncture K := by
  intro z hz
  by_contra hn
  obtain ⟨_,h₁,h₂⟩ := ((eventually_mem_set.mpr hz).and
    ((h.isOpen_compl.eventually_mem hn).filter_mono nhdsWithin_le_nhds)).exists
  exact h₂ h₁

/-- Bounded periodicity of a parameter solution forces the existence
of a single bounded logarithm on a higher half-plane, even when the
limit of the parameter might be on the boundary of D. -/
theorem Branch.period_disk (h : Branch F D k g r) (s : Sheet F D) (ht : 0 < τ)
    (hp : ∀ z ∈ high r, g (z+τ) = g z) :
    ∃ R ≥ r, ∃ A M, AnalyticOnNhd ℂ (A ∘ g) (high R) ∧
      ∀ z ∈ high R, target (A (g z)) = g z ∧ ‖A (g z)‖ ≤ M := by
  let _ := height_neBot
  obtain ⟨m,hm,M,_,hb⟩ := s.annulus
  obtain ⟨a,_,ha⟩ := periodic_limit (closed_no_holes (show IsClosed (closedBall (0:ℂ) M) from isClosed_closedBall))
    (isBounded_closedBall) ht h.hol
    (fun z hz => mem_closedBall_zero_iff.mpr (hb _ _ (h.exit hz)).2) hp
  have hn : a ≠ 0 := by
    have hu := ge_of_tendsto ha.norm ((above r).mono fun z hz => (hb _ _ (h.exit hz)).1)
    exact norm_pos_iff.mp (hm.trans_le hu)
  obtain ⟨A,R,hR⟩ := local_log hn
  obtain ⟨B,hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hR.hol.continuousOn
  obtain ⟨u,hu⟩ := eventually_atTop.mp (eventually_comap.mp
    (ha.eventually (eventually_mem_set.mpr (closedBall_mem_nhds a hR.pos))))
  have he (z : ℂ) (hz : z ∈ high (max r u)) : g z ∈ closedBall a R :=
    hu z.im ((le_max_right r u).trans (le_of_lt hz)) z rfl
  refine ⟨_,le_max_left r u,A,B,fun z hz => (hR.hol _ (he _ hz)).comp
    (h.hol z ((le_max_left r u).trans_lt (show max r u < z.im from hz))),?_⟩
  exact fun z hz => ⟨hR.right _ (he _ hz),hB _ (he _ hz)⟩

end LeanLibrary.EscapePaths
