module

public import LeanLibrary.ComplexDynamics.EscapePaths.OutgoingSector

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

def outgoingRegion (A : ℂ) (R : ℝ) := {z | R < (reverseTime A z).re}

theorem time_dual (h : A₀ ≠ 0) (z : ℂ) :
    reverseTime A₀ (reverseTime A₀ z) = z := by
  simp [reverseTime]
  field_simp

theorem time_large {ι : Type} {L : Filter ι} {z : ι → ℂ}
    (ht : Tendsto (fun n => (z n).re) L atTop) :
    Tendsto (reverseTime A₀ ∘ z) L (𝓝 0) := by
  have hh := tendsto_norm_atTop_iff_cobounded.mp
    (tendsto_atTop_mono (fun n => re_le_norm (z n)) ht)
  simpa only [reverseTime,comp_def,mul_inv,mul_zero] using
    (tendsto_inv₀_cobounded.comp hh).const_mul A₀⁻¹

theorem outgoing_small (ha : A₀ ≠ 0) {P : ℂ → Prop} (hp : ∀ᶠ z in 𝓝 (0:ℂ), P z) :
    ∃ R > (0:ℝ), ∀ z ∈ outgoingRegion A₀ R, P z := by
  have hh : Tendsto (reverseTime A₀) (comap Complex.re atTop) (𝓝 0) :=
    time_large (z := id) tendsto_comap
  obtain ⟨B,hB,h⟩ := mem_comap.mp (hh.eventually hp)
  obtain ⟨R,hr⟩ := eventually_atTop.mp hB
  refine ⟨max 1 R,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro z hz
  have hv : R ≤ (reverseTime A₀ z).re := (le_max_right _ _).trans (le_of_lt hz)
  have he : P (reverseTime A₀ (reverseTime A₀ z)) := h (hr _ hv)
  rwa [time_dual ha] at he

theorem Drift.near (h : Drift F A₀) :
    ∀ᶠ z in 𝓝 (0:ℂ), z ≠ 0 →
      (reverseTime A₀ (F z)).re + 1/2 < (reverseTime A₀ z).re := by
  have hh := (continuous_re.continuousAt.tendsto.comp h.2).eventually
    (lt_mem_nhds (show (1:ℝ)/2 < (1:ℂ).re by norm_num))
  rw [eventually_nhdsWithin_iff] at hh
  filter_upwards [hh] with z hz hn
  have he : 1/2 < (reverseTime A₀ z - reverseTime A₀ (F z)).re := hz hn
  rw [sub_re] at he
  linarith

end LeanLibrary.EscapePaths
