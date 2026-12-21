module

public import LeanLibrary.ComplexDynamics.TransitTranslation.Reciprocal

/-! TransitTranslation — Rigid. -/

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

theorem compare (ht : 0 < T) (hx : T/2 ≤ ‖x-1‖) (hy : T/2 ≤ ‖y-1‖) :
    ‖forward x-forward y‖ ≤ (1+4/T^2)*‖x-y‖ := by
  have hx' : x-1 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hy' : y-1 ≠ 0 := norm_pos_iff.mp (by linarith)
  have he : forward x-forward y = (x-y) - (x-y)/((x-1)*(y-1)) := by
    unfold forward;field_simp;ring
  rw [he,add_mul,one_mul]
  apply le_trans (norm_sub_le _ _)
  apply add_le_add le_rfl
  rw [norm_div,norm_mul,div_mul_eq_mul_div,mul_comm (4:ℝ),mul_div_assoc,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [inv_le_iff_one_le_mul₀ (by
    exact mul_pos (norm_pos_iff.mpr hx') (norm_pos_iff.mpr hy')),div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul hx hy (by linarith) (norm_nonneg _)]

def weight (n : ℕ) := 1 - 8/(n:ℝ)

theorem weight_step (hn : 10 ≤ (n:ℝ)) :
    0 < weight n ∧ weight n ≤ 1 ∧ weight n * (1+4/(n:ℝ)^2) ≤ weight (n+1) := by
  have hp : (0:ℝ) < n := by linarith
  unfold weight
  rw [Nat.cast_succ]
  refine ⟨sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith)),by linarith [show (0:ℝ) ≤ 8/n by positivity],?_⟩
  field_simp
  nlinarith [sq_nonneg (n:ℝ)]

theorem rigid {A B : ℕ → ℂ}
    (ha : ∀ᶠ n in atTop, A n = forward (A (n+1)) ∧ (n:ℝ)/2 ≤ ‖A (n+1)-1‖)
    (hb : ∀ᶠ n in atTop, B n = forward (B (n+1)) ∧ (n:ℝ)/2 ≤ ‖B (n+1)-1‖)
    (ht : Tendsto (fun n => A n - B n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, A n = B n := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    (ha.and (hb.and (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (10:ℝ)))))
  let D := fun n => weight n * ‖A n - B n‖
  have hh (n : ℕ) (hn : m ≤ n) : D n ≤ D (n+1) := by
    obtain ⟨⟨he,hx⟩,⟨he',hy⟩,h₀⟩ := hm n hn
    obtain ⟨hp,_,hw⟩ := weight_step h₀
    unfold D
    rw [he,he']
    apply le_trans (mul_le_mul_of_nonneg_left (compare (by linarith : 0 < (n:ℝ)) hx hy) hp.le)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  filter_upwards [eventually_ge_atTop m] with n hn
  have hv : D n ≤ 0 := by
    have hu := ht.norm
    rw [norm_zero] at hu
    apply ge_of_tendsto hu
    filter_upwards [eventually_ge_atTop n] with k hk
    have hx : D n ≤ D k := by
      induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => exact ih.trans (hh k (hn.trans hk))
    exact hx.trans (mul_le_of_le_one_left (norm_nonneg _) (weight_step (hm k (hn.trans hk)).2.2).2.1)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hv (weight_step (hm n hn).2.2).1) (norm_nonneg _)))

end LeanLibrary.TransitTranslation
