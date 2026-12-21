module

public import LeanLibrary.ComplexDynamics.EscapePaths.PortSection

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


open LeanLibrary.ProperInverseDisk

theorem cover_disk (ho : IsOpen D) (ha : AnalyticOnNhd ℂ F D) (hv : v ∈ ball v r)
    (hr : ball v r ⊆ regular_values)
    (hl : ∀ p ∈ D, F p ∈ ball v r → ∃ B, AnalyticOnNhd ℂ B (ball v r) ∧ B (F p) = p ∧
      MapsTo B (ball v r) D ∧ ∀ x ∈ ball v r, F (B x) = x) :
    IsEvenlyCovered (D.indicator F) v (D.indicator F ⁻¹' {v}) := by
  let T := D.indicator F
  have hm (x) (hx : T x ∈ ball v r) : x ∈ D := by
    by_contra hn
    exact (hr hx).1 (indicator_of_notMem hn F)
  have ht : AnalyticOnNhd ℂ T (T ⁻¹' ball v r) := by
    intro x hx
    have hu := hm _ hx
    exact (ha _ hu).congr ((ho.eventually_mem hu).mono fun _ hz => (indicator_of_mem hz F).symm)
  have hs (x) (hx : T x ∈ ball v r) :
      ∃ B, AnalyticOnNhd ℂ B (ball v r) ∧ B (T x) = x ∧ ∀ y ∈ ball v r, T (B y) = y := by
    have hh := hm x hx
    have he : T x = F x := indicator_of_mem hh _
    rw [he] at hx ⊢
    obtain ⟨B,hB,hi,hb,hr⟩ := hl _ hh hx
    exact ⟨B,hB,hi,fun y hy => (indicator_of_mem (hb hy) _).trans (hr y hy)⟩
  have hd (x) (hx : x ∈ T ⁻¹' ball v r) : deriv T x ≠ 0 := by
    obtain ⟨B,hB,hi,hb⟩ := hs _ hx
    have hh := (ht _ hx).differentiableAt.hasDerivAt.comp_of_eq (T x)
      (hB _ hx).differentiableAt.hasDerivAt hi.symm
    have he : T ∘ B =ᶠ[𝓝 (T x)] id := (isOpen_ball.eventually_mem hx).mono hb
    intro hz
    have hu := he.deriv_eq
    rw [hh.deriv,hz,zero_mul,deriv_id] at hu
    exact zero_ne_one hu
  refine sheets isOpen_ball hv (local_chart ht hd) ?_
  intro x hx
  obtain ⟨B,hB,hi,hb⟩ := hs _ hx
  exact inverse_sheet isOpen_ball isPreconnected_ball ht hx (hd _ hx) hB hi hb

def component (V : Set ℂ) := connectedComponentIn V 0

theorem in_component (h : MapsTo g Ω V) (ha : ContinuousOn g Ω) (hc : IsPreconnected Ω)
    (h₀ : u ∈ Ω) (hu : g u ∈ component V) : MapsTo g Ω (component V) := by
  have hh := (hc.image g ha).subset_connectedComponentIn (mem_image_of_mem g h₀)
    (image_subset_iff.mpr h)
  rw [← connectedComponentIn_eq hu] at hh
  exact image_subset_iff.mp hh

end LeanLibrary.EscapePaths
