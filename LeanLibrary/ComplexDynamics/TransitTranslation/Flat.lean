module

public import LeanLibrary.ComplexDynamics.PhaseAccuracy.Result

/-! Translation by one on every limiting critical profile. -/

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

def raw (L : Ultrafilter ℕ) (n : ℕ) (z : ℂ) := reciprocal Qzero (clock L n z)

variable {L : Ultrafilter ℕ}

theorem flat (hl : (L : Filter ℕ) ≤ atTop) (he : 0 < ε) (hs : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ closedBall (0:ℂ) ((n:ℝ)/2),
    clock L n z ≠ 0 ∧ ‖raw L n z - (z-n)‖ ≤ (n:ℝ)*ε := by
  obtain ⟨C,hC,h⟩ := profile_error (show 0 < ε/4 by positivity) (by linarith)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4*C/ε))]
    with n hn
  rw [div_lt_iff₀ he] at hn
  intro z hz
  have hh := mem_closedBall_zero_iff.mp hz
  have hx : (z-n).re ≤ -C := by
    rw [sub_re,natCast_re]
    nlinarith [re_le_norm z,Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨hv,hu⟩ := h (TransitBounds.late (n := n) hl) _ hx
  have hb : ‖z-(n:ℂ)‖ ≤ (n:ℝ)*2 := by
    apply le_trans (norm_sub_le _ _)
    rw [Complex.norm_natCast];linarith [norm_nonneg z]
  refine ⟨hv,hu.trans ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hb he.le]

theorem raw_analytic (hl : (L : Filter ℕ) ≤ atTop) (hz : clock L n z ≠ 0) :
    AnalyticAt ℂ (raw L n) z := by
  have hd : AnalyticAt ℂ (clock L n) z :=
    (clock_entire hl n).analyticAt _
  exact ((analyticAt_const.fun_mul hd).fun_inv (mul_ne_zero
    (coeff_ne (show Qzero ∈ baseClass from Or.inl rfl)) hz)).neg

end LeanLibrary.TransitTranslation
