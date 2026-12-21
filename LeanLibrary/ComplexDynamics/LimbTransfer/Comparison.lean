module

public import LeanLibrary.ComplexDynamics.RotationSheets.Result

/-! Comparison of rotation coordinates above one closed wake. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LimbTransfer

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.RotationSheets LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.SatelliteSector
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {ξ η : ℝ} {k : ℕ} {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

theorem section_turn (hs : Sign s) (hx : param x ∈ outside)
    (he : branch s (param x) = turn x) (hc : c ∈ outside) :
    turn (sectionAt s x c) = branch s c := by
  have hn := slitPlane_ne_zero (log_slit hc hs)
  have ho := slitPlane_ne_zero (log_slit hx hs)
  have hk := kappa_size.2.2
  rw [turn,sectionAt,mul_add,mul_div_cancel₀ _ hk,exp_add,exp_sub,exp_log hn,exp_log ho,
    ← turn,he]
  rw [he] at ho
  rw [mul_div_assoc',div_eq_iff ho]
  ring

theorem branch_upper (hc : c ∈ outside) (hs : Sign s) :
    ‖branch s c‖ ≤ 4 := by
  have hn := norm_le_two_of_mem_mandelbrotSet hc.1.1
  have hu : ‖Complex.sqrt (1-4*c)‖^2 ≤ 9 := by
    rw [← norm_pow,sq_sqrt]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    norm_num
    linarith
  unfold branch
  apply (norm_add_le _ _).trans
  rw [norm_one,norm_mul,show ‖s‖ = 1 by rcases hs with rfl|rfl <;> simp]
  nlinarith

theorem exp_distance (hr : SmallAngles r) (ha : ‖x-y‖ < r) :
    ‖x-y‖ * ‖turn y‖ ≤ ‖turn x-turn y‖ ∧
      ‖turn x-turn y‖ ≤ 10*‖x-y‖ * ‖turn y‖ := by
  have he : turn x-turn y = (turn (x-y)-1)*turn y := by
    rw [sub_mul,one_mul]
    congr 1
    rw [turn,turn,turn,← exp_add,← mul_add,sub_add_cancel]
  rw [he,norm_mul]
  exact ⟨mul_le_mul_of_nonneg_right (hr.lower _ (mem_ball_zero_iff.mpr ha)) (norm_nonneg _),
    mul_le_mul_of_nonneg_right (hr.upper _ (mem_ball_zero_iff.mpr ha)) (norm_nonneg _)⟩

theorem branch_distance (hs : Sign s) (c d : ℂ) :
    ‖branch s c-branch s d‖ = ‖Complex.sqrt (1-4*c)-Complex.sqrt (1-4*d)‖ := by
  rw [branch,branch,add_sub_add_left_eq_sub,← mul_sub,norm_mul,
    show ‖s‖ = 1 by rcases hs with rfl|rfl <;> simp,one_mul]

theorem compare (hr : SmallAngles r) (hs : Sign s) {t : ℂ} (ht : Sign t)
    (hy : param y ∈ outside) (hx : ‖x-y‖ < r)
    (h₁ : turn x = branch s (param x)) (h₂ : turn y = branch s (param y))
    (h₃ : turn z = branch t (param x)) (h₄ : turn w = branch t (param y)) :
    ‖x-y‖ ≤ 40 * ‖z-w‖ := by
  by_cases hh : ‖z-w‖ < r
  · have hl := (exp_distance hr hx).1
    have hu := (exp_distance hr hh).2
    rw [h₁,h₂,branch_distance hs] at hl
    rw [h₃,h₄,branch_distance ht] at hu
    exact (le_mul_of_one_le_right (norm_nonneg _) (branch_size hy hs)).trans
      (hl.trans (hu.trans (by nlinarith [branch_upper hy ht,norm_nonneg (z-w)])))
  linarith [norm_nonneg (z-w)]

end LeanLibrary.LimbTransfer
