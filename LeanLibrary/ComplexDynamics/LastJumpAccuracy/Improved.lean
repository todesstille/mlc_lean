module

public import LeanLibrary.ComplexDynamics.LastJumpAccuracy.Reduced

/-! LastJumpAccuracy — Improved. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LastJumpAccuracy

open Complex Function Set Filter Metric Topology

open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

open LeanLibrary.FullCopyMarks

open LeanLibrary.RationalSatelliteChains LeanLibrary.FixedCopyStart LeanLibrary.ReadingPhysicalMarks
open LeanLibrary.CardioidPortrait LeanLibrary.MandelbrotConnected
variable {n k b d : ℕ} {Q C w R E t B : ℝ}

open LeanLibrary.SatellitePlanes

variable {P : Plane}

open LeanLibrary.PhysicalTransfer

variable {A : System} {δ : ℝ}

open LeanLibrary.PhysicalCriterion LeanLibrary.TransferLoss
open LeanLibrary.ParentLogExpansion
variable {L M G Z D μ ρ κ T K α : ℝ} {l : ℕ}

open LeanLibrary.TerminalReciprocals

open LeanLibrary.TerminalTransfer

variable {p₀ : ℕ → ℕ} {v : ℕ → ℝ} {m : ℕ} {s : ℕ → ℝ}

open LeanLibrary.TerminalPath

open LeanLibrary.DropCover LeanLibrary.CopyLogScale

open LeanLibrary.LargeLastJump

open LeanLibrary.LevelDebits LeanLibrary.DropPredecessors LeanLibrary.RelativeAccuracy
open LeanLibrary.UniformCopyRate LeanLibrary.CopyDiameterLimit LeanLibrary.LastBlockJump
variable {q : ℕ → ℝ}

def Improved (A : System) (d : ℕ) (Q M L ρ : ℝ) :=
  ∀ {P : Plane} {n}, Signed P.angle n → High Q P.angle n → d < n →
    ∃ s, Estimates P.sectors n s A.R A.E A.t ∧
      -M ≤ Real.log (diam (levelLocus P.sectors n) / s (n+1)) ∧
      Real.log (diam (levelLocus P.sectors n) / s (n+1)) ≤ M * reduced P.q L ρ n

theorem remove (g : Inputs A d B) (hd : 2 ≤ d) (hg : 0 < G)
    (acc : Accuracy A d Q G L ρ) :
    ∃ Q' M : ℝ, Q ≤ Q' ∧ 0 < M ∧ Improved A d Q' M L ρ := by
  obtain ⟨Q₀,C₀,hc,hs⟩ := jumps A
  obtain ⟨Qd,J,hj,hjump⟩ := hs d hd (start_again g (by omega))
  let M := max G (max (|Real.log J| + 2) (G*(3+|Real.log C₀|)))
  let q := max Q (max A.Q (max Q₀ Qd))
  have hg' : G ≤ M := le_max_left ..
  refine ⟨q,M,le_max_left ..,hg.trans_le hg',?_⟩
  intro P n h hq hn
  have hh {x : ℝ} (he : x ≤ q) : High x P.angle n := fun i hi => he.trans_lt (hq i hi)
  have hv : Valid A P n := ⟨h,hh ((le_max_left ..).trans (le_max_right ..))⟩
  obtain ⟨s,e,hl,hu⟩ := acc h (hh (le_max_left ..)) hn
  refine ⟨s,e,(neg_le_neg hg').trans hl,?_⟩
  let b := n-d
  have he : b+d = n := by unfold b; omega
  have hb : b < n := by omega
  have hw := total_reduced P hb L ρ
  have hr := reduced_one P.q_one L ρ n
  have hp := zero_le_one.trans hr
  rcases le_total (C₀*W P b) (P.q n) with ha|ha
  · have hu' := jump_log hjump he hv
      (hh ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))))
      (tail_high (hh ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))) he)
      e (g.compare hv) hj ha
    apply hu'.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show |Real.log J|+2 ≤ M from (le_max_left ..).trans (le_max_right ..)) hp)
    linarith [le_mul_of_one_le_right (abs_nonneg (Real.log J)) hr, le_abs_self (Real.log J)]
  have he' := Real.log_le_log (P.q_pos n) ha
  rw [Real.log_mul hc.ne' (zero_lt_one.trans_le (W_one P b)).ne'] at he'
  have hl' : remainder P.q L ρ n ≤ (3+|Real.log C₀|)*reduced P.q L ρ n := by
    have h1 := le_mul_of_one_le_right (abs_nonneg (Real.log C₀)) hr
    unfold remainder reduced at *
    linarith [le_abs_self (Real.log C₀)]
  apply hu.trans
  exact ((mul_le_mul_of_nonneg_left hl' hg.le).trans_eq (mul_assoc G _ _).symm).trans
    (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) hp)

theorem corollary (g : Inputs A d B) (hd : 2 ≤ d) (ht : A.t⁻¹ ≤ T)
    (hp : 0 < κ) (hl : 2*κ ≤ 1/8) (ha : 0 ≤ α) (hr : α < ρ) (hr' : ρ < 1)
    (losses : LossBounds d Q T κ K C α) :
    ∃ Q' M : ℝ, 4 ≤ Q' ∧ 0 < M ∧ Improved A d Q' M (span (4*K) ρ) ρ := by
  obtain ⟨q,m,hq,hm,h⟩ := theorem_B g (by omega) ht hp hl ha hr hr' losses
  obtain ⟨q',m',hh,hm',h'⟩ := remove g hd hm h
  exact ⟨q',m',hq.trans hh,hm',h'⟩

end LeanLibrary.LastJumpAccuracy
