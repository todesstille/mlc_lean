module

public import LeanLibrary.ComplexDynamics.EscapePaths.PortCritical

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


/-- The only possible accumulation point of the marked orbit is zero. -/
theorem InvariantArc.closed_post {σ : J → J} (h : InvariantArc F D q σ) :
    IsClosed (post F) := by
  let t (i : ℕ) := σ^[i] 1
  have he (i : ℕ) : t (i+1) = σ (t i) := iterate_succ_apply' ..
  have hp (i : ℕ) : 0 < t i := by
    induction i with
    | zero => exact zero_lt_one
    | succ i ih => rw [he]; exact (h.order _ ih).1
  have hm : Antitone t := antitone_nat_of_succ_le fun i => by
    rw [he]; exact (h.order _ (hp i)).2.le
  let l := ⨅ i, t i
  have hl : Tendsto t atTop (𝓝 l) := tendsto_atTop_iInf hm
  have hf : σ l = l := tendsto_nhds_unique (h.motion.continuousAt.tendsto.comp hl)
    (((tendsto_add_atTop_iff_nat 1).mpr hl).congr' (Eventually.of_forall he))
  have hz : l = 0 := by
    by_contra hn
    exact (h.order _ (lt_of_le_of_ne (show (0:J) ≤ l from l.property.1)
      (Ne.symm hn))).2.ne hf
  have hu : Tendsto (fun n : ℕ => F^[n] 1) atTop (𝓝 0) := by
    rw [hz] at hl
    have hh := h.cont.continuousAt.tendsto.comp hl
    rw [h.start] at hh
    apply hh.congr'
    apply Eventually.of_forall
    intro i
    change q (t i) = F^[i] 1
    induction i with
    | zero => exact h.stop
    | succ i ih => rw [he,← h.step,ih,iterate_succ_apply']
  exact hu.isCompact_insert_range.isClosed

end LeanLibrary.EscapePaths
