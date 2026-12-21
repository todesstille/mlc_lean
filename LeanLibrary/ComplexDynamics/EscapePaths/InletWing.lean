module

public import LeanLibrary.ComplexDynamics.EscapePaths.PuncturedLift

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


def belowStrip (R : ℝ) :=
  comap Complex.im atBot ⊓ 𝓟 {t : ℂ | |t.re| ≤ R}

/-- The inductive hypothesis at the zero end only concerns inverse
sheets separated from the local inverse at zero. -/
def SmallEnds (F : ℂ → ℂ) (D : Set ℂ) : Prop :=
  ∀ {g r}, LogSheet F D g 1 (-1) r →
    ∃ b ∉ D, ∀ R : ℝ, Tendsto g (belowStrip R) (𝓝 b)

def wing (η₀ : ℂ) (r : ℝ) := far r ∪ quadrant η₀ r

theorem wing_inlet (hr : 0 ≤ r) : wing η₀ r ⊆ inlet := by
  rintro t (ht|ht)
  · exact hr.trans_lt ht
  exact ht.1

theorem wing_large (hs : η₀ = 1 ∨ η₀ = -1) (ht : z ∈ wing η₀ r) :
    r < ‖z‖ := by
  rcases ht with ht|ht
  · exact lt_of_lt_of_le ht (re_le_norm z)
  have he := lt_of_lt_of_le (show r < (η₀*z).im from ht.2) (im_le_norm (η₀*z))
  rcases hs with rfl|rfl <;> simpa using he

theorem wing_at {P : ℂ → Prop} (hs : η₀ = 1 ∨ η₀ = -1) (h : ∀ᶠ z in infinityInlet, P z)
    (r : ℝ) : ∃ R > r, ∀ z ∈ wing η₀ R, P z := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (eventually_comap.mp (eventually_inf_principal.mp h))
  obtain ⟨R,hR⟩ := exists_gt (max (max T 0) r)
  refine ⟨R,(le_max_right ..).trans_lt hR,?_⟩
  intro z hz
  have hb : max T 0 < R := (le_max_left ..).trans_lt hR
  exact ht ‖z‖ (((le_max_left ..).trans_lt hb).trans (wing_large hs hz)).le z rfl
    (wing_inlet ((le_max_right ..).trans hb.le) hz)

theorem inlet_next : Tendsto (fun z : ℂ => z+1) infinityInlet infinityInlet := by
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (tendsto_atTop.mpr ?_),tendsto_principal.mpr ?_⟩
  · intro R
    filter_upwards [inlet_large (R+1)] with z hz
    have hh := norm_sub_le (z+1) 1
    rw [add_sub_cancel_right,norm_one] at hh
    change R ≤ ‖z+1‖
    linarith
  filter_upwards [at_inlet] with z hz
  simpa using inlet_succ hz 1

def nextLog (A₀ : ℂ) (U : ℂ → ℂ) (t : ℂ) := inletLog A₀ (U (t+1))

theorem PassageCharts.below (h : PassageCharts F D Y U L A₀) (hU : InletDecay U) :
    Tendsto (nextLog A₀ U) infinityInlet (belowStrip 1) := by
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (tendsto_atBot.mpr ?_),
    tendsto_principal.mpr (Eventually.of_forall fun _ => inletLog_real _ _)⟩
  intro R
  filter_upwards [inlet_next.eventually (h.clock hU (-R))] with z hz
  change (inletLog A₀ (U (z+1))).im ≤ R
  linarith [hz.2]

end LeanLibrary.EscapePaths
