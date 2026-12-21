module

public import LeanLibrary.ComplexDynamics.EscapePaths.RayExclusion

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


def InletDecay (U : ℂ → ℂ) : Prop :=
  ∃ M > (0:ℝ), ∀ z ∈ inlet, ‖U z‖ * ‖z‖ ≤ M

open LeanLibrary.InouShishikuraDomain

theorem inlet_decay (r : MarkedStrip.Parametrization g U) : InletDecay (outValue U) := by
  refine ⟨18,by norm_num,?_⟩
  intro t ht
  have hh := (r.ends _ (inlet_add ht)).2
  have hb : ‖t‖ ≤ 1 + ‖t+1‖ := by
    have hh := norm_sub_le (t+1) 1
    rw [add_sub_cancel_right,norm_one] at hh
    linarith
  rw [outValue,norm_div,show ‖criticalValue‖ = 4/27 by norm_num [criticalValue]]
  linarith [mul_le_mul_of_nonneg_left hb (norm_nonneg (U (t+1)))]

def infinityInlet : Filter ℂ := comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 inlet

theorem at_inlet : ∀ᶠ z in infinityInlet, z ∈ inlet :=
  (show ∀ᶠ z in 𝓟 inlet, z ∈ inlet from mem_principal.mpr Subset.rfl).filter_mono inf_le_right

theorem inlet_large (R : ℝ) : ∀ᶠ z in infinityInlet, R < ‖z‖ :=
  (tendsto_comap.eventually (eventually_gt_atTop R)).filter_mono inf_le_left

theorem inlet_dist (ht : z ∈ inlet) (n : ℕ) : (n:ℝ) ≤ ‖z+n‖ := by
  have h := re_le_norm (z+n)
  rw [add_re,natCast_re] at h
  linarith [show 0 < z.re from ht]

theorem inlet_growth (ht : z ∈ inlet) (n : ℕ) : ‖z‖ ≤ 2*‖z+n‖ := by
  have he := norm_sub_le (z+n) n
  rw [add_sub_cancel_right,norm_natCast] at he
  linarith [inlet_dist ht n]

theorem InletDecay.small (h : InletDecay U) (he : 0 < ε) :
    ∀ᶠ z in infinityInlet, ∀ n : ℕ, ‖U (z+n)‖ < ε := by
  obtain ⟨M,hM,hu⟩ := h
  filter_upwards [at_inlet,inlet_large (2*M/ε)] with z hz ht n
  have hh := (div_lt_iff₀ he).mp ht
  have hl := hu _ (inlet_succ hz n)
  by_contra! hle
  have hb := mul_le_mul_of_nonneg_right hle (norm_nonneg (z+n))
  linarith [mul_le_mul_of_nonneg_left (inlet_growth hz n) he.le]

theorem InletDecay.zero (h : InletDecay U) :
    Tendsto U infinityInlet (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h.small he] with z hz
  simpa using hz 0

end LeanLibrary.EscapePaths
