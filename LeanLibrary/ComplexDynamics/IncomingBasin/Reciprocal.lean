module

public import LeanLibrary.ComplexDynamics.BasinTransit.Result

/-! Incoming Fatou coordinate on the full parabolic basin. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.IncomingBasin

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

open LeanLibrary.TransitOrigin LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.OuterBridge
open LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
variable {c : ℂ} {B ε : ℝ} {K : Set ℂ}

open LeanLibrary.FlightVariation LeanLibrary.TransitGreen LeanLibrary.MeridianArc
variable {u v X : ℕ → ℂ} {w t s : ℂ} {R : ℝ} {k j : ℕ}

open LeanLibrary.FlightTransport
variable {d : ℂ} {J : ℕ}

open LeanLibrary.BasinTransit

def centered (w : ℂ) (n : ℕ) := (quadraticMap (1/4))^[n] w - 1/2

def recPos (w : ℂ) (n : ℕ) := -(centered w n)⁻¹

def basin := {w : ℂ | ∃ k : ℕ, 1 < (recPos w k).re}

theorem centered_step (w : ℂ) (k : ℕ) :
    centered w (k+1) = centered w k + (centered w k)^2 := by
  rw [centered,centered,iterate_succ_apply',quadraticMap]
  ring

theorem critical (k : ℕ) : centered 0 k = (RealPassage.entry k:ℂ) := by
  induction k with
  | zero => norm_num [centered,RealPassage.entry]
  | succ k ih =>
    rw [centered_step,ih]
    simp [RealPassage.entry,iterate_succ_apply',RealPassage.advance]

theorem critical_base : recPos 0 0 = 2 := by norm_num [recPos,centered]

theorem rec_step (hx : centered w k ≠ 0) (hy : centered w (k+1) ≠ 0) :
    recPos w (k+1) = recPos w k + 1 + (recPos w k-1)⁻¹ := by
  have hh : 1 + centered w k ≠ 0 := by
    intro he
    rw [centered_step,show centered w k + centered w k^2 =
      centered w k*(1+centered w k) by ring,he,mul_zero] at hy
    contradiction
  rw [recPos,recPos,centered_step,show centered w k + centered w k^2 =
    centered w k*(1+centered w k) by ring,
    show -(centered w k)⁻¹-1 = -(1+centered w k)/centered w k by field_simp;ring]
  field_simp
  ring

theorem nonzero (h : 1 < (recPos w k).re) : centered w k ≠ 0 := by
  intro he
  norm_num [recPos,he] at h

theorem step (h : 1 < (recPos w k).re) :
    recPos w (k+1) = recPos w k + 1 + (recPos w k-1)⁻¹ ∧
    (recPos w k).re+1 ≤ (recPos w (k+1)).re := by
  have hx := nonzero h
  have he : centered w (k+1) ≠ 0 := by
    rw [centered_step,show centered w k + centered w k^2 =
      centered w k*(1+centered w k) by ring]
    refine mul_ne_zero hx fun hh => ?_
    have ht : centered w k = -1 := by linear_combination hh
    simp [recPos,ht] at h
  refine ⟨rec_step hx he,?_⟩
  rw [rec_step hx he,add_re,add_re,one_re,inv_re,sub_re,one_re]
  exact le_add_of_nonneg_right (div_nonneg (by linarith) (normSq_nonneg _))

theorem march (h : 1 < (recPos w k).re) (n : ℕ) :
    (recPos w k).re + n ≤ (recPos w (n+k)).re := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add,Nat.cast_succ,← add_assoc]
    exact (add_le_add_left ih 1).trans
      (step (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 < (recPos w (n+k)).re)).2

end LeanLibrary.IncomingBasin
