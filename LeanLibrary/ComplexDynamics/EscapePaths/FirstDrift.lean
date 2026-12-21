module

public import LeanLibrary.ComplexDynamics.EscapePaths.ArcLaunch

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

open scoped ComplexConjugate
open LeanLibrary.SectorReflection LeanLibrary.HornContinuation

theorem Drift.congr (h : Drift F A₀) (he : F =ᶠ[𝓝 0] g) : Drift g A₀ := by
  refine ⟨h.1,h.2.congr' ?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with z hz
  rw [hz]

theorem Drift.reflected (h : Drift F A₀) : Drift (mirror F) (conj A₀) := by
  have hh : Tendsto (conj : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (continuous_conj.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}:Set ℂ)ᶜ))
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact show conj z ≠ 0 by simpa using (show z ≠ 0 from hz)
  have he := (continuous_conj.continuousAt.tendsto.comp (h.2.comp hh))
  simpa [Drift,mirror,comp_def,reverseTime,h.1] using he

theorem lower_drift : ∃ A, Drift lower A := by
  obtain ⟨A,hA⟩ := one_drift HornAttraction.one_petal
  have he : HornAttraction.full =ᶠ[𝓝 0] renorm := by
    filter_upwards [first_sheet.op.mem_nhds first_sheet.inside] with z hz
    exact indicator_of_mem (connectedComponentIn_subset _ _ hz) _
  exact ⟨conj A,(hA.congr he).reflected⟩

theorem lower_unit : deriv lower 0 = 1 := by
  simpa [lower] using (reflected_derivative HornContinuation.multiplier).deriv

end LeanLibrary.EscapePaths
