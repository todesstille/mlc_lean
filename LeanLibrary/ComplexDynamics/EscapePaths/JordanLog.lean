module

public import LeanLibrary.ComplexDynamics.EscapePaths.LogHomeo

public import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies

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

theorem jordan_ball (h : IsJordanDomain D) (h0 : (0:ℂ) ∈ D) :
    ∃ e : ℂ ≃ₜ ℂ, e 0 = 0 ∧ e '' ball 0 1 = D := by
  let C := frontier D
  have hh (S : Set ℂ) (hs : IsPreconnected S) (hm : S ⊆ Cᶜ) (ha : (S ∩ D).Nonempty) :
      S ⊆ D := by
    refine hs.subset_of_closure_inter_subset h.isOpen ha ?_
    intro z hz
    by_contra hn
    exact hm hz.2 (by rw [show C = _ from h.isOpen.frontier_eq]; exact ⟨hz.1,hn⟩)
  have he : D = filledHull C \ C := by
    have hu : D ⊆ filledHull C \ C := by
      intro z hz
      have hc : z ∉ C := fun hf => (show z ∈ closure D \ D from h.isOpen.frontier_eq ▸ hf).2 hz
      exact ⟨mem_filledHull_iff.mpr (h.isBounded.subset
        (hh _ isPreconnected_connectedComponentIn (connectedComponentIn_subset Cᶜ z)
          ⟨z,mem_connectedComponentIn hc,hz⟩)),hc⟩
    exact Subset.antisymm hu (hh _
      h.isJordanCurve_frontier.isJordanDomain_filledHull_sdiff.isConnected.isPreconnected
      (fun _ hx => hx.2) ⟨_,hu h0,h0⟩)
  obtain ⟨e,he₀,_,hb,_⟩ := h.isJordanCurve_frontier.exists_homeomorph_image_sphere_of_mem
    (show (0:ℂ) ∈ filledHull C \ C by rwa [← he])
  exact ⟨e,he₀,hb.trans he.symm⟩

def closedLog (D : Set ℂ) := target ⁻¹' Dᶜ
def closedHigh := {z : ℂ | 0 ≤ z.im}

theorem jordan_log (h : IsJordanDomain D) (h0 : (0:ℂ) ∈ D) :
    ∃ l : ℂ ≃ₜ ℂ, l '' closedHigh = closedLog D ∧
      l '' (EscapePaths.high 0) = target ⁻¹' (closure D)ᶜ := by
  obtain ⟨e,he,hb⟩ := jordan_ball h h0
  obtain ⟨l,hl⟩ := log_homeo e he
  have hc : e '' closedBall 0 1 = closure D := by
    rw [← closure_ball _ one_ne_zero,e.image_closure,hb]
  have hp : (0:ℝ) < 2*Real.pi := by positivity
  refine ⟨l,?_,?_⟩
  · ext z
    obtain ⟨w,rfl⟩ := l.surjective z
    rw [l.injective.mem_set_image,closedLog,mem_preimage,mem_compl_iff,hl,← hb,
      e.injective.mem_set_image,mem_ball_zero_iff,not_lt,target_norm,Real.one_le_exp_iff]
    exact (mul_nonneg_iff_of_pos_left hp).symm
  · ext z
    obtain ⟨w,rfl⟩ := l.surjective z
    rw [l.injective.mem_set_image,mem_preimage,mem_compl_iff,hl,← hc,
      e.injective.mem_set_image,mem_closedBall_zero_iff,not_le,target_norm,Real.one_lt_exp_iff]
    exact (mul_pos_iff_of_pos_left hp).symm

end LeanLibrary.EscapePaths
