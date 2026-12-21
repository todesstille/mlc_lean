module

public import LeanLibrary.ComplexDynamics.CopyLogScale.Scale

/-! CopyLogScale — Telescope. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CopyLogScale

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

open LeanLibrary.PhysicalCriterion

open LeanLibrary.TransferLoss

variable {T κ K : ℝ} {q : ℕ → ℝ} {v y : ℕ → ℕ → ℝ} {l m N : ℕ}

open LeanLibrary.TruncatedMarks

variable {u : ℕ} {α : ℝ}

open LeanLibrary.LevelDebits

variable {f : ℕ → ℝ} {D c ρ L : ℝ} {F : Finset ℕ}

open LeanLibrary.DropPredecessors

open scoped Classical

open LeanLibrary.DropCover

open LeanLibrary.DropMass

variable {s : ℕ → ℝ} {a : ℝ}

theorem adjacent_log (e : Estimates P.sectors n s A.R A.E A.t)
    (hi : 0 < i) (hn : i ≤ n) :
    |Real.log (s i) - Real.log (s (i+1)) - 2*Real.log (P.q i)| ≤
      32/A.R * (1/P.q i) := by
  have hh : |Real.log (s (i+1) * (P.q i)^2 / s i)| ≤ 32*((1/P.q i)/A.R) :=
    (e.ratio i hi hn).2.2.2
  have hp := e.positive i hi (by omega)
  have hp' := e.positive (i+1) (by omega) (by omega)
  have hq := P.q_pos i
  rw [Real.log_div (by positivity) hp.ne',Real.log_mul hp'.ne' (by positivity),Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  rw [← abs_neg,show -(Real.log (s i) - Real.log (s (i+1)) - 2*Real.log (P.q i)) =
    Real.log (s (i+1)) + 2*Real.log (P.q i) - Real.log (s i) by ring]
  exact hh.trans_eq (by ring)

/-- The reciprocal error counts only the intervening levels, including
the final denominator. -/
theorem telescope (e : Estimates P.sectors n s A.R A.E A.t)
    (hi : 0 < i) (hj : i ≤ j) (hn : j ≤ n+1) :
    |Real.log (s i) - Real.log (s j) - 2*(mass P.q j - mass P.q i)| ≤
      32/A.R * recips P.q i j := by
  induction j, hj using Nat.le_induction with
  | base => simp [recips]
  | succ k hk ih =>
    have hh := adjacent_log e (show 0 < k by omega) (by omega)
    rw [mass_succ,recips,Finset.sum_Ico_succ_top hk]
    have he := abs_add_le
      (Real.log (s i) - Real.log (s k) - 2*(mass P.q k - mass P.q i))
      (Real.log (s k) - Real.log (s (k+1)) - 2*Real.log (P.q k))
    have hg := ih (by omega)
    unfold recips at hg
    apply le_trans _ ((he.trans (add_le_add hg hh)).trans_eq (by rw [← mul_add]))
    exact le_of_eq (congrArg (fun x : ℝ => |x|) (by ring))

theorem located_log (e : Estimates P.sectors n s A.R A.E A.t)
    (hi : 0 < i) (hn : i ≤ n) (hr : P.rad 0 i n ≤ A.t)
    (ha : 0 < a) (hc : P.rad 0 i n ≤ a / P.q i) :
    Real.log (diam (levelLocus P.sectors n)) ≤
      Real.log (136*a) + Real.log (s i) - Real.log (P.q i) := by
  cases i with
  | zero => omega
  | succ i =>
    have hh := (e.upper P.main hn le_rfl hr hc).2
    have hp := e.positive (i+1) hi (by omega)
    have hq := P.q_pos (i+1)
    have hs := Real.log_le_log (diam_pos e le_rfl) hh
    rw [show 136*s (i+1)*(a/P.q (i+1)) = (136*a)*s (i+1)/P.q (i+1) by ring,
      Real.log_div (by positivity) hq.ne',Real.log_mul (by positivity) hp.ne'] at hs
    exact hs

end LeanLibrary.CopyLogScale
