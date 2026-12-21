module

public import LeanLibrary.ComplexDynamics.EscapePaths.Preimage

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

theorem Sheet.cut (s : Sheet F D) (hc : IsPreconnected D) (h1 : (1:ℂ) ∈ D) :
    ∃ K ⊆ D, Cut K := by
  obtain ⟨q,hq⟩ := (s.op.isConnected_iff_isPathConnected.mp
    ⟨⟨_,s.inside⟩,hc⟩).joinedIn _ s.inside _ h1
  let _ : ContractibleSpace J := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,left_mem_Icc.mpr zero_le_one⟩
  exact ⟨range q,range_subset_iff.mpr hq,isPathConnected_range q.continuous,
    (isCompact_range q.continuous).isClosed,⟨0,q.source⟩,⟨1,q.target⟩⟩

theorem BoundaryLoop.preimage (p : BoundaryLoop D b) (s : Sheet F D)
    (hc : IsPreconnected D) (h1 : (1:ℂ) ∈ D) (h : EndCharts F D)
    (hv : v ∈ D) (he : F v = target (b 0)) :
    ∃ Y X c r, Inverse F D Y ∧ c ∉ D ∧ RightInverse F D Y X c r ∧
      ∀ᶠ n : ℕ in atTop, ∃ f, RegularPath F D f (repeatTarget b n) ∧ f 0 = v ∧
        f 1 = X (b 0+n) := by
  obtain ⟨K,hK,d⟩ := s.cut hc h1
  exact d.preimage s ⟨p.cont,p.shift,fun t hz =>
    p.outside t (hK (d.closed.closure_eq ▸ hz))⟩ h hv he

theorem first_one : (1:ℂ) ∈ firstDomain := by
  let S := insert (1:ℂ) (ball (0:ℂ) 1)
  have hc : IsPreconnected S :=
    isPreconnected_ball.subset_closure (subset_insert _ _) (by
      rw [closure_ball (0:ℂ) one_ne_zero]
      exact insert_subset (by simp) ball_subset_closedBall)
  have hD : S ⊆ HornRamification.projected :=
    insert_subset (HornAttraction.crit_in_domain 0) HornRamification.disk
  exact hc.subset_connectedComponentIn (Or.inr (mem_ball_self one_pos)) hD (Or.inl rfl)

theorem lower_one : (1:ℂ) ∈ lowerDomain := by
  change star (1:ℂ) ∈ firstDomain
  rw [star_one]; exact first_one

theorem first_preimage (p : BoundaryLoop lowerDomain b)
    (hv : v ∈ lowerDomain) (he : lower v = target (b 0)) :
    ∃ Y X c r, Inverse lower lowerDomain Y ∧ c ∉ lowerDomain ∧
      RightInverse lower lowerDomain Y X c r ∧
      ∀ᶠ n : ℕ in atTop, ∃ f, RegularPath lower lowerDomain f (repeatTarget b n) ∧
        f 0 = v ∧ f 1 = X (b 0+n) :=
  p.preimage lower_sheet lower_connected lower_one first_ends hv he

end LeanLibrary.EscapePaths
