module

public import LeanLibrary.ComplexDynamics.TransitTranslation.Slope

/-! TransitTranslation — Reciprocal. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitTranslation

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.AnalyticMotion LeanLibrary.PhaseAccuracy LeanLibrary.QuadraticShot

variable {J m : ℕ} {T : ℝ}

variable {L : Ultrafilter ℕ}

theorem growth (hl : (L : Filter ℕ) ≤ atTop) (x : ℂ) :
    ∀ᶠ n : ℕ in atTop, clock L n x ≠ 0 ∧ (n:ℝ)/2 ≤ ‖raw L n x - 1‖ := by
  filter_upwards [flat hl (show 0 < (1:ℝ)/4 by norm_num) (by norm_num),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4*‖x‖+4))]
    with n hn hm
  obtain ⟨hc,he⟩ := hn x (mem_closedBall_zero_iff.mpr (by linarith))
  refine ⟨hc,?_⟩
  have hh := norm_le_norm_sub_add (raw L n x) 1
  rw [norm_one] at hh
  have ha := norm_sub_norm_le (n:ℂ) x
  rw [norm_sub_rev (n:ℂ),Complex.norm_natCast] at ha
  have hb := norm_sub_norm_le (x-n) (raw L n x)
  rw [norm_sub_rev (x-n) (raw L n x)] at hb
  linarith

def forward (z : ℂ) := z + 1 + (z-1)⁻¹

theorem transform (hx : x ≠ 0) (hn : reciprocal Qzero x - 1 ≠ 0) :
    reciprocal Qzero (Qzero x) = forward (reciprocal Qzero x) := by
  rw [reciprocal,quadratic_coeff] at hn
  rw [reciprocal,reciprocal,quadratic_coeff,Qzero,forward]
  have hh : x + 27/16*x^2 ≠ 0 := by
    intro he
    apply hn
    field_simp
    apply mul_left_cancel₀ hx
    linear_combination -16 * he
  have hi : (16:ℂ)+x*27 ≠ 0 := by
    intro he
    apply hh
    linear_combination x/16 * he
  have hj : (-16:ℂ)-x*27 ≠ 0 := by rw [sub_eq_add_neg,← neg_add];exact neg_ne_zero.mpr hi
  field_simp
  ring_nf
  field_simp
  ring

theorem recurrence (hl : (L : Filter ℕ) ≤ atTop) (x : ℂ) :
    ∀ᶠ n : ℕ in atTop, raw L n x = forward (raw L (n+1) x) := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (growth hl x)] with n hn
  have hh : raw L (n+1) x - 1 ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (by positivity) hn.2)
  unfold raw
  rw [clock_step hl]
  exact transform hn.1 hh

theorem advance (hl : (L : Filter ℕ) ≤ atTop) (x : ℂ) :
    Tendsto (fun n => raw L n x - raw L (n+1) x) atTop (𝓝 1) := by
  have hh : Tendsto (fun n => ‖raw L (n+1) x - 1‖) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (growth hl x),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*b))] with n hn hm
    have hu := hn.2
    rw [Nat.cast_add,Nat.cast_one] at hu
    linarith
  have he := (tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp hh)).const_add 1
  rw [add_zero] at he
  apply he.congr'
  filter_upwards [recurrence hl x] with n hn
  rw [hn,forward]
  exact show 1+(raw L (n+1) x-1)⁻¹ = _ by abel

end LeanLibrary.TransitTranslation
