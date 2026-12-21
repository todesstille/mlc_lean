module

public import LeanLibrary.ComplexDynamics.EscapePaths.StageMotion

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

open LeanLibrary.SatelliteCrossing LeanLibrary.RotationSheets LeanLibrary.BlockWindow
variable {Pₙ : ℕ → ℂ → ℂ}

open LeanLibrary.RotationTree LeanLibrary.RationalSatelliteChains
open LeanLibrary.PhysicalDiskTower LeanLibrary.FixedCopyStart LeanLibrary.LiftedFamily
variable {d : ℕ} {L : ℝ}

open LeanLibrary.ExteriorCylinder LeanLibrary.ExteriorTower LeanLibrary.LocalExteriorLift
open LeanLibrary.FamilyReturn LeanLibrary.SignedFamily LeanLibrary.DigitReturn
open LeanLibrary.RotationInverse LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.PetalExtension
open LeanLibrary.RotationOutlet LeanLibrary.LocatedReturn LeanLibrary.SignedOrbit
open LeanLibrary.SatelliteTower
variable {t z : ℂ} {m₀ : ℤ}

open LeanLibrary.CriticalInverse LeanLibrary.InouShishikura
variable {o : Selection} {u₀ : Stage o d} {f₀ : ℕ → Stage o d}

local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)

variable {s : ℂ}

open LeanLibrary.OutgoingRigidity LeanLibrary.SignedFatouSheet


variable {ang : ℕ → ℚ} {m₁ : ℤ} {F₁ F₂ : ℂ → ℂ → ℂ} {D₁ D₂ E₁ E₂ : ℂ → Set ℂ}
  {α₁ α₂ : ℂ → ℂ} {W₀ : List (ℂ × ℤ)} {O₁ O₂ : Operator} {R₁ R₂ : ℝ}

theorem generated_unique
    (h : Generated O₁ O₂ R₁ R₂ W₀ F₁ D₁ α₁ E₁)
    (k : Generated O₁ O₂ R₁ R₂ W₀ F₂ D₂ α₂ E₂) :
    F₁ = F₂ ∧ D₁ = D₂ ∧ α₁ = α₂ ∧ E₁ = E₂ := by
  induction h generalizing F₂ D₂ α₂ E₂ with
  | start_family => cases k; exact ⟨rfl,rfl,rfl,rfl⟩
  | push _ _ _ ih =>
    cases k with
    | push h' _ _ =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ih h'
      exact ⟨rfl,rfl,rfl,rfl⟩

theorem unit_history (ang : ℕ → ℚ) (d : ℕ) :
    history (units ang) (d+1) = ((if d = 0 then 1 else -1),digitOf (ang d)) ::
      history (units ang) d := by cases d <;> simp [history,top,bottom,units]

theorem generated_large
    (h : Generated O₁ O₂ R₁ R₂ (history (units ang) d) F₁ D₁ α₁ E₁) :
    ∀ i < d, R₂ < |(digitOf (ang i):ℝ)| := by
  induction d generalizing F₁ D₁ α₁ E₁ with
  | zero => intro i hi; omega
  | succ d ih =>
    rw [unit_history] at h
    cases h with
    | push h _ hu =>
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
      · exact hu
      exact ih h _ hl

theorem Stage.early (f : Stage o d) (i : ℕ) (hi : i < d) :
    o.threshold < ((f.ang i).den:ℝ) := by
  have hh := generated_large f.generated i hi
  rwa [absolute_digit (f.signed i hi.le)] at hh

end LeanLibrary.EscapePaths
