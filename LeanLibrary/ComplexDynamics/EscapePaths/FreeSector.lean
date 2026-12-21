module

public import LeanLibrary.ComplexDynamics.EscapePaths.PassageCharts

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

theorem Branches.free_step {A : ℂ} (h : Branches F D S Ω g gₙ)
    (d : (0:ℂ) ∉ S) (ha : Drift F A) (hm : M ⊆ Ω)
    (hl : TendstoUniformlyOn gₙ (fun _ => 0) atTop M) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ M,
      ‖reverseTime A (gₙ (n+1) z) - reverseTime A (gₙ n z) - 1‖ ≤ ε := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhdsWithin_iff.mp
    (Metric.tendsto_nhds.mp ha.2 ε he)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    (Metric.tendstoUniformlyOn_iff.mp hl _ hr)] with n hn z hz
  have hnz : gₙ (n+1) z ≠ 0 := fun h₀ => d (h₀ ▸ h.avoids (n+1) (hm hz))
  have hh := hb (show gₙ (n+1) z ∈ ball 0 r ∩ {0}ᶜ from
    ⟨mem_ball.mpr (by rw [dist_comm]; exact hn _ hz),hnz⟩)
  rw [← dist_eq_norm,← h.step n z (hm hz)]
  exact le_of_lt hh


theorem Branches.free_sector (h : Branches F D S Ω g gₙ) (hz : (0:ℂ) ∉ S)
    (ha : Drift F A₀) (ho : IsOpen Ω) (hd : IsPreconnected Ω)
    (hr : ∀ z ∈ Ω, deriv g z ≠ 0) (hu : u ∈ Ω)
    (hl : Tendsto (fun n => gₙ n u) atTop (𝓝 0)) (hm : M ⊆ Ω) (hc : IsCompact M)
    (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ z ∈ M, ‖reverseTime A₀ (gₙ n z) - n‖ ≤ ε*n := by
  have hh := (h.disks ho hr hz).shrink hd hu hm hc hl
  refine uniform_drift (T := fun n z => reverseTime A₀ (gₙ n z)) ?_ hc he
    (h.free_step hz ha hm hh (half_pos he))
  intro n
  exact (continuousOn_const.mul ((h.analytic n).continuousOn.mono hm)).inv₀
    (fun z he => mul_ne_zero ha.1 (fun h₀ => hz (h₀ ▸ h.avoids n (hm he))))

theorem History.append (h : History F D v p k) (h' : History F D p w i) :
    History F D v w (i+k) := by
  refine ⟨?_,by rw [iterate_add_apply,h.value,h'.value]⟩
  intro j hj
  rcases lt_or_ge j k with hl|hl
  · exact h.inside j hl
  have he := h'.inside (j-k) (by omega)
  rwa [← h.value,← iterate_add_apply,Nat.sub_add_cancel hl] at he

theorem Branches.history (h : Branches F D S Ω g gₙ) (hz : v ∈ Ω) (n : ℕ) :
    History F D (gₙ n v) (g v) n := by
  induction n with
  | zero => exact ⟨by simp,by rw [h.start,iterate_zero_apply]⟩
  | succ n ih =>
    exact (show History F D (gₙ (n+1) v) (gₙ n v) 1 from
      ⟨by intro j hj; have : j = 0 := by omega
          subst j; exact h.inside n hz,h.step n v hz⟩).append ih

end LeanLibrary.EscapePaths
