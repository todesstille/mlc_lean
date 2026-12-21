module

public import LeanLibrary.ComplexDynamics.EscapePaths.LogTower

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

open LeanLibrary.ParabolicDrift

/-- Positive time along inverse iterates. -/
def reverseTime (A z : ℂ) := (A*z)⁻¹

theorem reverse_scale (A z : ℂ) : reverseTime A z = -petalScale 0 A 1 z := by
  simp [reverseTime,petalScale]

def Drift (F : ℂ → ℂ) (A : ℂ) : Prop :=
  A ≠ 0 ∧ Tendsto (fun z => reverseTime A z - reverseTime A (F z)) (𝓝[≠] 0) (𝓝 1)

theorem one_drift (h : Dynamics.HasParabolicPetalNumber F 0 1) : ∃ A, Drift F A := by
  obtain ⟨hn,g,hg,ha,he⟩ :=
    Dynamics.hasParabolicPetalNumber_iff_exists_eventuallyEq_pow_mul.mp h
  obtain ⟨hc,hv⟩ := factor_continuous hn hg.continuousAt
  have ht := step_limit hn hg.continuousAt ha hc hv
  have hl : Tendsto (petalFactor 0 1 g) (𝓝 0) (𝓝 1) := by
    simpa only [hv] using hc.tendsto
  have hh := scale_difference hn ha he rfl hl (fun _ _ _ => return_factor)
    (fun _ _ _ _ => scale_step hn ha)
  refine ⟨g 0,ha,(ht.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [hh] with z hz
  simp only [reverse_scale,neg_sub_neg,hz.2]

theorem Branches.time_step {A : ℂ} (h : Branches F D Kᶜ Ω g gₙ)
    (d : Cut K) (ha : Drift F A) (hm : M ⊆ Ω)
    (hl : TendstoUniformlyOn gₙ (fun _ => 0) atTop M) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ M,
      ‖reverseTime A (gₙ (n+1) z) - reverseTime A (gₙ n z) - 1‖ ≤ ε := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhdsWithin_iff.mp
    (Metric.tendsto_nhds.mp ha.2 ε he)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    (Metric.tendstoUniformlyOn_iff.mp hl _ hr)] with n hn z hz
  have hnz : gₙ (n+1) z ≠ 0 := fun h₀ => h.avoids (n+1) (hm hz) (h₀.symm ▸ d.zero)
  have hh := hb (show gₙ (n+1) z ∈ ball 0 r ∩ {0}ᶜ from
    ⟨mem_ball.mpr (by rw [dist_comm]; exact hn _ hz),hnz⟩)
  rw [← dist_eq_norm,← h.step n z (hm hz)]
  exact le_of_lt hh

end LeanLibrary.EscapePaths
