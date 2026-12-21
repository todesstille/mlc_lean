module

public import LeanLibrary.ComplexDynamics.InnerMultiplier.Extension

/-! InnerMultiplier — Radial. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InnerMultiplier

open LeanLibrary.RotationSheets LeanLibrary.LimbSheets LeanLibrary.SatelliteSector
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.RotationTree LeanLibrary.SchlichtReciprocal

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

/-- The multiplier range on which a fixed compact estimate applies,
together with the full radial path from 0 to 1. -/
def patch (s : ℝ) : Set ℂ := closedBall 0 s ∪ (Complex.ofReal '' Icc (0:ℝ) 1)

theorem loss_bound {s : ℝ} (hs : s < 1) (hw : ‖w‖ ≤ s) :
    loss w ≤ 1+14/(1-s)^2 := by
  have hp := pow_le_pow_left₀ (show 0 ≤ 1-s by linarith)
    (show 1-s ≤ 1-‖w‖ by linarith) 2
  rw [loss,← mul_div_assoc]
  exact add_le_add le_rfl (div_le_div₀ (by norm_num) (by linarith)
    (pow_pos (by linarith) _) hp)

theorem radial {s : ℝ} (_hr : 0 < r)
    (hl : Real.exp (-(Real.pi*r)) ≤ s) (hu : s < 1) :
    ∃ z ∈ half r, turn z = s := by
  have hs : 0 < s := (Real.exp_pos _).trans_le hl
  have hp := Real.pi_pos
  have h₀ := Real.log_neg hs hu
  rw [← Real.exp_log hs,Real.exp_le_exp] at hl
  let t := -Real.log s/(2*Real.pi)
  have ht : 0 < t := div_pos (neg_pos.mpr h₀) (by positivity)
  have hn : t < r := by
    unfold t
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨(t:ℂ)*I,⟨mem_ball_zero_iff.mpr ?_,?_⟩,?_⟩
  · rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos ht];exact hn
  · simpa
  have he : kappa * (↑t * I) = (Real.log s:ℂ) := by
    rw [kappa,show t = -Real.log s/(2*Real.pi) by rfl]
    push_cast
    have hh : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
    field_simp
    linear_combination -Real.log s * Complex.I_sq
  rw [turn,he,← Complex.ofReal_exp,Real.exp_log hs]

theorem patch_estimate {s : ℝ} (hr : 0 < r) (hs : s < 1) :
    ∃ C > (0:ℝ), ∀ {p θ V D P n}, 0 < p → 1 < Rat.den θ →
    RationalAttachments.Step p θ.den V θ (D,param (P 0)) →
    Node (p*θ.den) D r P → Bounds P r (p*θ.den) n →
    ∃ g, Inside (p*θ.den) D (P 0) g ∧
      (∀ z ∈ half r, g (turn z) = P z) ∧
      (∀ w ∈ disk, ‖g w-P 0‖ * ((p*θ.den:ℕ):ℝ)^2 ≤ loss w * factor r * 2^n) ∧
      ∀ w ∈ patch s, ‖g w-P 0‖ * ((p*θ.den:ℕ):ℝ)^2 ≤ C * 2^n := by
  let b := max s (Real.exp (-(Real.pi*r)))
  have hb : b < 1 := max_lt hs (Real.exp_lt_one_iff.mpr (by have := Real.pi_pos;nlinarith))
  let C := (1+14/(1-b)^2)*factor r
  have hc : 0 < C := mul_pos (by positivity) (factor_pos hr)
  refine ⟨max C r,lt_max_of_lt_left hc,?_⟩
  intro p θ V D P n hp hq hu d h
  obtain ⟨g,hg,he,hl⟩ := bound hp hq hu d hr h
  refine ⟨g,hg,he,hl,fun w hw => ?_⟩
  by_cases hv : ‖w‖ ≤ b
  · apply (hl w (mem_ball_zero_iff.mpr (hv.trans_lt hb))).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (mul_le_mul_of_nonneg_right (loss_bound hb hv) (factor_pos hr).le).trans (le_max_left ..)
  rcases hw with hw|⟨u,hu,rfl⟩
  · exact False.elim (hv ((mem_closedBall_zero_iff.mp hw).trans (le_max_left ..)))
  rw [norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1] at hv
  rcases hu.2.eq_or_lt with rfl|hu'
  · rw [ofReal_one,hg.anchor,sub_self,norm_zero,zero_mul];positivity
  obtain ⟨z,hz,hz'⟩ := radial hr ((le_max_right ..).trans (lt_of_not_ge hv).le) hu'
  rw [← hz',he _ hz]
  apply (h _ hz.1 _ (mem_ball_self hr)).1.trans
  rw [sub_zero,mul_comm]
  exact mul_le_mul_of_nonneg_right ((mem_ball_zero_iff.mp hz.1).le.trans (le_max_right ..))
    (by positivity)

end LeanLibrary.InnerMultiplier
