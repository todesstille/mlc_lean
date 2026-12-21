module

public import LeanLibrary.ComplexDynamics.EscapePaths.InletDecay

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


theorem PassageCharts.slit (h : PassageCharts F D Y U L A₀) (hU : InletDecay U) :
    ∀ᶠ z in infinityInlet, -reverseTime A₀ (U z) ∈ slitPlane := by
  obtain ⟨M,hM,hu⟩ := hU
  have hn := norm_pos_iff.mpr h.drift.1
  let C := 1 + ‖A₀‖ * M
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hc : 0 < C := by linarith
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp
    (Metric.tendsto_nhds.mp h.drift.2 (1/(2*C)) (by positivity))
  have hs : InletDecay U := ⟨M,hM,hu⟩
  have ht : Tendsto (fun z => ‖A₀ * U z‖) infinityInlet (𝓝 0) := by
    simpa using (hs.zero.const_mul A₀).norm
  filter_upwards [at_inlet,hs.small hδ,ht.eventually (gt_mem_nhds
    (by positivity : 0 < (4*C)⁻¹))] with z hz hz' hh
  let x (n : ℕ) := reverseTime A₀ (U (z+n))
  have hx : 4*C < ‖x 0‖ := by
    simp only [x,reverseTime,Nat.cast_zero,add_zero,norm_inv]
    exact (lt_inv_comm₀ (by positivity) (norm_pos_iff.mpr
      (mul_ne_zero h.drift.1 (h.omits z hz)))).mpr hh
  have hg (n : ℕ) : (n:ℝ) ≤ C * ‖x n‖ := by
    have h₀ := h.omits _ (inlet_succ hz n)
    rw [show ‖x n‖ = ‖A₀ * U (z+n)‖⁻¹ by simp only [x,reverseTime,norm_inv],
      ← div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr (mul_ne_zero h.drift.1 h₀)),norm_mul]
    have h₁ := (mul_le_mul_of_nonneg_left (inlet_dist hz n)
      (norm_nonneg (U (z+n)))).trans (hu _ (inlet_succ hz n))
    unfold C
    linarith [mul_le_mul_of_nonneg_left h₁ hn.le]
  have hw (n : ℕ) : ‖x n - x (n+1) - 1‖ ≤ 1/(2*C) := by
    have h₁ := hd (show U (z+n) ∈ ball 0 δ ∩ {0}ᶜ from
      ⟨mem_ball_zero_iff.mpr (hz' n),h.omits _ (inlet_succ hz n)⟩)
    simp only [mem_ofPred_eq,dist_eq_norm,h.end_eq _ (inlet_succ hz n)] at h₁
    simp only [x,Nat.cast_succ,← add_assoc]
    exact le_of_lt h₁
  simpa only [x,Nat.cast_zero,add_zero] using ray_exclusion hC x hx hg hw

end LeanLibrary.EscapePaths
