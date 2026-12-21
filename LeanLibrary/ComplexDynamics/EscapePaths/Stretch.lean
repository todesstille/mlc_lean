module

public import LeanLibrary.ComplexDynamics.EscapePaths.PreimageMotion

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

local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {ρ : ℝ} {L : ℂ × ℂ → ℂ}

variable {d B x₀ : ℝ} {length : ℕ → ℝ} {leftEnd rightEnd : ℝ → ℂ} {Z : ℕ → ℝ → ℂ → ℂ}

/-- One compact parametrization for paths whose length tends to
infinity. Each bounded interval at either end is ultimately fixed. -/
def halfTime (d x : ℝ) := x / max (1-2*x) (2*x/d)

def travel (d : ℝ) (t : J) :=
  if t.val ≤ 1/2 then halfTime d t.val else d - halfTime d (1-t.val)

def toward (x : ℝ) := x / (1-2*x)

theorem halfTime_pos (hd : 0 < d) (x : ℝ) : 0 < max (1-2*x) (2*x/d) := by
  rcases le_or_gt x 0 with hx|hx
  · exact lt_max_of_lt_left (by linarith)
  · exact lt_max_of_lt_right (by positivity)

theorem halfTime_range (hd : 0 < d) (hx : 0 ≤ x₀) :
    0 ≤ halfTime d x₀ ∧ halfTime d x₀ ≤ d/2 := by
  refine ⟨div_nonneg hx (halfTime_pos hd _).le,(div_le_iff₀ (halfTime_pos hd _)).mpr ?_⟩
  have hh := (div_le_iff₀ hd).mp (le_max_right (1-2*x₀) (2*x₀/d))
  linarith

theorem halfTime_full (hd : 0 < d) (hx : 1-2*x₀ ≤ 2*x₀/d) : halfTime d x₀ = d/2 := by
  apply (div_eq_iff (halfTime_pos hd _).ne').mpr
  rw [max_eq_right hx]
  field_simp

theorem travel_cont (hd : 0 < d) : Continuous (travel d) := by
  have h : Continuous (halfTime d) := by
    unfold halfTime
    exact continuous_id.div (by fun_prop) fun x => (halfTime_pos hd x).ne'
  apply continuous_if_le continuous_subtype_val continuous_const
    (h.comp continuous_subtype_val).continuousOn
    (continuous_const.sub (h.comp (continuous_const.sub continuous_subtype_val))).continuousOn
  intro t ht
  change t.val = 1/2 at ht
  change halfTime d t.val = d - halfTime d (1-t.val)
  rw [ht,show (1:ℝ)-1/2 = 1/2 by norm_num,
    halfTime_full hd (show 1-2*(1/2:ℝ) ≤ 2*(1/2:ℝ)/d by norm_num; positivity)]
  ring

theorem travel_range (hd : 0 < d) (t : J) : travel d t ∈ Icc 0 d := by
  unfold travel
  have h₁ := halfTime_range hd t.property.1
  have h₂ := halfTime_range hd (sub_nonneg.mpr t.property.2)
  split <;> constructor <;> linarith

@[simp] theorem travel_start (d : ℝ) : travel d 0 = 0 := by
  simp [travel,halfTime]

@[simp] theorem travel_end (d : ℝ) : travel d 1 = d := by
  simp [travel,halfTime]; norm_num

end LeanLibrary.EscapePaths
