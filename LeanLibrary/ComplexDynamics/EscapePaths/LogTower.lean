module

public import LeanLibrary.ComplexDynamics.EscapePaths.BackwardTower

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

theorem target_derivative (u : ℂ) : deriv target u ≠ 0 := by
  have hh : HasDerivAt target (kappa * turn (-u) * (-1)) u :=
    (turn_deriv (-u)).comp u (hasDerivAt_id' u).neg
  exact hh.deriv.symm ▸ mul_ne_zero (mul_ne_zero kappa_size.2.2 (Complex.exp_ne_zero _))
    (neg_ne_zero.mpr one_ne_zero)

theorem Cut.complement (h : Cut K) : Kᶜ ⊆ regular_values :=
  fun _ hz => ⟨fun he => hz (he.symm ▸ h.zero),fun he => hz (he.symm ▸ h.one)⟩

theorem Backward.log_tower (h : Backward F D ξ) (s : RegularCover F D)
    (d : Cut K) (hi : ∀ z ∈ D, F z ∉ K → z ∉ K)
    (hu : target u ∉ K) (h0 : target u = ξ 0) :
    ∃ gₙ, Branches F D Kᶜ (outer K u) target gₙ ∧ (∀ n, gₙ n u = ξ n) ∧
      ∀ M ⊆ outer K u, IsCompact M → ∃ B > (0:ℝ), ∀ z ∈ M, ∀ n, ‖gₙ n z‖ ≤ B * ‖ξ n‖ := by
  have he : target u ∉ closure K := by rwa [d.closed.closure_eq]
  have hw : u ∈ outer K u := mem_connectedComponentIn he
  have hc : IsSimplyConnected (outer K u) :=
    log_exterior isClosed_closure d.path.isConnected.isPreconnected.closure
      (subset_closure d.zero) he
  obtain ⟨gₙ,hg,ha⟩ := h.branches s (outer_open K u) hc hw d.complement hi
    (fun z _ => target_analytic z) (fun _ hz hx => outer_avoids hz (subset_closure hx)) h0
  refine ⟨_,hg,ha,fun M hm hM => ?_⟩
  have hd := hg.disks (outer_open K u) (fun _ _ => target_derivative _)
    (show (0:ℂ) ∉ Kᶜ from fun h => h d.zero)
  obtain ⟨B,hB,hb⟩ := hd.compact isPreconnected_connectedComponentIn hw hm hM
  exact ⟨B,hB,fun z hz n => by simpa [ha n] using hb z hz n⟩

theorem Branches.collapse (h : Branches F D Kᶜ (outer K u) target gₙ)
    (d : Cut K) (hu : u ∈ outer K u) (hl : Tendsto (fun n => gₙ n u) atTop (𝓝 0))
    (hm : M ⊆ outer K u) (hc : IsCompact M) :
    TendstoUniformlyOn gₙ (fun _ => 0) atTop M :=
  (h.disks (outer_open K u) (fun _ _ => target_derivative _)
    (show (0:ℂ) ∉ Kᶜ from fun h => h d.zero)).shrink
      isPreconnected_connectedComponentIn hu hm hc hl

end LeanLibrary.EscapePaths
