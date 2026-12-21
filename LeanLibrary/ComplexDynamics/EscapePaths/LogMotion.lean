module

public import LeanLibrary.ComplexDynamics.EscapePaths.CommonLift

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


/-- The two endpoints differ by one on the cover on every sufficiently
late compact parameter window. -/
structure LogMotion (E : ℕ → ℂ → Set ℂ) (b : J → ℂ) (C : ℕ → J → ℂ → ℂ) : Prop where
  near : ∀ a, NearPath a b C
  stop : b 1 = b 0 + 1
  step : ∀ a, ∀ᶠ p in nearby a, C p.1 1 p.2 = C p.1 0 p.2 + 1
  out : ∀ a, ∀ᶠ p in nearby a, ∀ t, target (C p.1 t p.2) ∈ E p.1 p.2

def projectMotion (C : ℕ → J → ℂ → ℂ) := fun n t => target ∘ C n t

theorem NearPath.project (h : NearPath a b C) :
    NearPath a (target ∘ b) (projectMotion C) := by
  obtain ⟨ρ,hρ,hh⟩ := h.joint
  refine ⟨target_cont.comp h.cont,h.hol.mono fun _ hp t => (target_analytic _).comp (hp t),
    ⟨ρ,hρ,hh.mono fun _ hn => target_cont.comp_continuousOn hn⟩,?_⟩
  intro ε hε
  have hK := (isCompact_range h.cont).cthickening (r := 1)
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous target_cont.continuousOn) ε hε
  filter_upwards [h.limit _ (lt_min one_pos (half_pos hδ))] with p hp t
  have hh := hp t
  rw [← dist_eq_norm] at hh
  rw [← dist_eq_norm]
  exact (hu _ (mem_cthickening_of_dist_le _ _ _ _ (mem_range_self t) (hh.trans (min_le_left _ _)))
    _ (self_subset_cthickening _ (mem_range_self t))
    (hh.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ)))).le

theorem LogMotion.motion (h : LogMotion E b C) :
    TargetMotion E (target ∘ b) (projectMotion C) :=
  motion_of_near (fun a => (h.near a).project) h.out

theorem LogMotion.meets (h : LogMotion E b C) :
    Meets (projectMotion C) (projectMotion C) 0 1 := by
  intro K hK
  filter_upwards [on_compact hK (fun a _ => h.step a)] with n hn z hz
  change target (C n 0 z) = target (C n 1 z)
  rw [hn _ hz]
  simpa using (target_nat (C n 0 z) 1).symm

end LeanLibrary.EscapePaths
