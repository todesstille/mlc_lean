module

public import LeanLibrary.ComplexDynamics.EscapePaths.RootInputs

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

open LeanLibrary.OutgoingPassage LeanLibrary.OutgoingRigidity LeanLibrary.QuantitativeInverse
variable {b₀ Z₀ Y₀ : ℂ → ℂ} {H₀ C₀ K₀ : ℝ} {j₀ : ℕ} {a₀ : ℕ → ℂ}

variable {e : Calibration} {k₀ : ℕ}

open LeanLibrary.AnalyticMotion
variable {P₀ U₀ : ℕ → ℂ → ℂ} {M₀ : ℕ → ℝ} {S₀ : ℕ → Set ℂ}

def slow (t : J) : J := ⟨t.val/(1+t.val),by
  have ht := t.property.1
  constructor
  · positivity
  rw [div_le_iff₀ (by positivity)]
  linarith⟩

theorem slow_step (t : J) (ht : 0 < t) : 0 < slow t ∧ slow t < t := by
  change 0 < t.val at ht
  change 0 < t.val/(1+t.val) ∧ t.val/(1+t.val) < t.val
  exact ⟨by positivity,div_lt_self ht (by linarith)⟩

def inputTime (t : J) := (((t.val)⁻¹:ℝ):ℂ)

theorem input_mem {t : J} (ht : 0 < t) : inputTime t ∈ AttractingSector.target := by
  change 0 < t.val at ht
  change 1 ≤ (inputTime t).re
  simp only [inputTime,ofReal_re]
  exact one_le_inv₀ ht |>.mpr t.property.2

theorem input_step {t : J} (ht : 0 < t) : inputTime (slow t) = inputTime t + 1 := by
  change 0 < t.val at ht
  simp only [inputTime,slow,inv_div]
  push_cast
  have hv : (t.val:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  field_simp

def inputArc (U : ℂ → ℂ) (t : J) :=
  if t = 0 then 0 else U (inputTime t) / criticalValue

theorem input_val {t : J} (ht : 0 < t) :
    inputArc U t = U (inputTime t) / criticalValue := ite_eq_right (ne_of_gt ht)

theorem input_start : inputArc U 0 = 0 := ite_eq_left rfl

theorem input_ne (h : RegularOrbit.Reference g U) {t : J} (ht : 0 < t) : inputArc U t ≠ 0 := by
  rw [input_val ht]
  exact div_ne_zero (h.small _ (input_mem ht)).1 cv_nonzero

theorem input_injective (h : RegularOrbit.Reference g U) : Injective (inputArc U) := by
  intro t s he
  rcases eq_or_ne t 0 with rfl|ht
  · rcases eq_or_ne s 0 with rfl|hs
    · rfl
    exact False.elim (input_ne h (unitInterval.pos_iff_ne_zero.mpr hs) (he.symm.trans input_start))
  have ht' := unitInterval.pos_iff_ne_zero.mpr ht
  rcases eq_or_ne s 0 with rfl|hs
  · exact False.elim (input_ne h ht' (he.trans input_start))
  have hs' := unitInterval.pos_iff_ne_zero.mpr hs
  rw [input_val ht',input_val hs'] at he
  have he' := h.injective (input_mem ht') (input_mem hs') ((div_left_inj₀ cv_nonzero).mp he)
  exact Subtype.ext (by simpa [inputTime] using he')

theorem input_linear (h : RegularOrbit.Reference g U) (t : J) :
    ‖inputArc U t‖ ≤ 18*t.val := by
  rcases eq_or_ne t 0 with rfl|ht
  · simp [input_start]
  have hu := unitInterval.pos_iff_ne_zero.mpr ht
  have hp : 0 < t.val := hu
  have hb := (h.ends _ (input_mem hu)).2
  have he : ‖inputTime t‖ = t.val⁻¹ := by
    rw [inputTime,norm_real,Real.norm_of_nonneg (by positivity)]
  rw [he,mul_add,mul_one,← div_eq_mul_inv] at hb
  have hl := (div_le_iff₀ hp).mp (show ‖U (inputTime t)‖ / t.val ≤ 8/3 by
    linarith [norm_nonneg (U (inputTime t))])
  rw [input_val hu,norm_div,show ‖criticalValue‖ = 4/27 by norm_num [criticalValue]]
  linarith

end LeanLibrary.EscapePaths
