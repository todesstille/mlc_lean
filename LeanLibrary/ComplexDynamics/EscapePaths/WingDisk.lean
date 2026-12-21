module

public import LeanLibrary.ComplexDynamics.EscapePaths.WingContinuation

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


theorem inlet_tail {P : ℂ → Prop} (h : ∀ᶠ z in infinityInlet, P z) (r : ℝ) :
    ∃ R > r, ∀ z ∈ inlet, R < ‖z‖ → P z := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (eventually_comap.mp (eventually_inf_principal.mp h))
  obtain ⟨R,hR⟩ := exists_gt (max T r)
  exact ⟨R,(le_max_right ..).trans_lt hR,fun z hz h' =>
    ht _ (((le_max_left ..).trans_lt hR).trans h').le z rfl hz⟩

theorem wing_connected (hs : η₀ = 1 ∨ η₀ = -1) (hr : 0 ≤ R) :
    IsPreconnected (wing η₀ R) := by
  obtain ⟨u,hu,hu'⟩ := quadrant_point hs hr
  exact (far_convex R).isPreconnected.union u hu hu' (quadrant_convex _ _).isPreconnected

structure TipSection (F : ℂ → ℂ) (D : Set ℂ) (Y : ℂ → ℂ) (L : ℝ)
    (Z : ℂ → ℂ) (v : ℂ) (δ : ℝ) (k : ℕ) : Prop where
  pos : 0 < δ
  hol : AnalyticOnNhd ℂ Z (ball v δ)
  inside : MapsTo Z (ball v δ) (outlet L)
  history : ∀ t ∈ ball v δ, History F D (Y (Z t)) t k

theorem PassageCharts.section_disk (h : PassageCharts F D Y U L A₀) (hs : s = 1 ∨ s = -1)
    (hd : ball v (2*δ) ⊆ (post F)ᶜ) (hδ : 0 < δ)
    (hu : u ∈ ball v δ) (hh : comesFrom F D Y L s c p u) :
    ∃ Z k, TipSection F D Y L Z v δ k ∧ p = target (s * Z u + c) := by
  obtain ⟨w,hw,hp,j,hj⟩ := hh
  have hk : closedBall v δ ⊆ ball v (2*δ) := closedBall_subset_ball (by linarith)
  obtain ⟨B,hB,hY,i,hB₀,hH⟩ := h.develop (g := id) isOpen_ball (simply_disk _ (by positivity))
    (hk (ball_subset_closedBall hu)) analyticOnNhd_id (fun _ hx => hd hx)
    (by simp) hw hj (isCompact_closedBall _ _) hk
  exact ⟨B,j+i,⟨hδ,hB.mono ball_subset_closedBall,hY.mono_left ball_subset_closedBall,
    fun _ ht => hH _ (ball_subset_closedBall ht)⟩,by rw [hB₀,signed_minus hs,hp]⟩

theorem InvariantArc.post_subset {σ : J → J} (h : InvariantArc F D q σ) : post F ⊆ D := by
  have hh (n : ℕ) : F^[n] 1 = q (σ^[n] 1) := by
    induction n with
    | zero => exact h.stop.symm
    | succ i ih => rw [iterate_succ_apply',iterate_succ_apply',ih,h.step]
  rintro _ (rfl|⟨n,rfl⟩)
  · exact h.start ▸ h.inside 0
  change F^[n] 1 ∈ D
  rw [hh]
  exact h.inside _

end LeanLibrary.EscapePaths
