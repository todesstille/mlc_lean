module

public import LeanLibrary.ComplexDynamics.DropMass.Result

/-! Part II, §§3 and 4. Logarithms of physical scales and localization at the cut. -/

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

def recips (q : ℕ → ℝ) (i j : ℕ) := ∑ k ∈ Finset.Ico i j, 1/q k

theorem mass_succ (q : ℕ → ℝ) (i : ℕ) :
    mass q (i+1) = mass q i + Real.log (q i) := Finset.sum_range_succ _ _

theorem period_log (P : Plane) (i : ℕ) :
    Real.log (chainPeriod P.angle i:ℝ) = mass P.q i := by
  induction i with
  | zero => simp [chainPeriod,mass]
  | succ i ih =>
    rw [P.main.2.periods,Nat.cast_mul,Real.log_mul (x := (chainPeriod P.angle i:ℝ))
      (by exact_mod_cast (chain_positive P.angle i).ne')
      (show ((P.angle i).den:ℝ) ≠ 0 from (P.q_pos i).ne'),ih,mass_succ]
    rfl

theorem period_pos (P : Plane) (i : ℕ) : 0 < (chainPeriod P.angle i:ℝ) := by
  exact_mod_cast chain_positive P.angle i

theorem recips_bound (hq : ∀ i, 1 ≤ q i) (i j : ℕ) :
    recips q i j ≤ ((j-i:ℕ):ℝ) := by
  have he := Finset.sum_le_card_nsmul (Finset.Ico i j) (fun k => 1/q k) 1
    (fun k _ => div_le_self zero_le_one (hq k))
  simpa only [recips,nsmul_eq_mul,Nat.card_Ico,mul_one] using he

theorem scale_log (e : Estimates P.sectors n s A.R A.E A.t)
    (hi : 0 < i) (hn : i ≤ n+1) :
    |Real.log (s i) + 2*mass P.q i + Real.log (P.q 0)| ≤
      Real.log 35 + 32/A.R * ∑ k ∈ Finset.range i, 1/P.q k := by
  rw [← period_log]
  exact e.scales i hi hn

theorem diam_pos (e : Estimates P.sectors n s A.R A.E A.t) (hi : i ≤ n) :
    0 < diam (levelLocus P.sectors i) :=
  lt_of_lt_of_le (div_pos (mul_pos (e.positive _ (by omega) (by omega)) A.disk)
    (by norm_num)) (e.lower i hi)

theorem relative_lower (e : Estimates P.sectors n s A.R A.E A.t) (hi : i ≤ n) :
    Real.log (A.R/544) ≤
      Real.log (diam (levelLocus P.sectors i) / s (i+1)) := by
  have hs := e.positive (i+1) (by omega) (by omega)
  apply Real.log_le_log (div_pos A.disk (by norm_num))
  rw [le_div_iff₀ hs]
  exact (by ring : A.R/544 * s (i+1) = s (i+1)*A.R/544).le.trans (e.lower _ hi)

/-- Exponential decay in the prefix mass. The cutoff on 32/R here is
absolute and is not needed for the sharp scale estimate above. -/
theorem scale_upper (v : Valid A P n) (h : High (32/A.R) P.angle n) (e : Estimates P.sectors n s A.R A.E A.t)
    (hi : 0 < i) (hn : i ≤ n+1) :
    Real.log (s i) ≤ Real.log 35 - mass P.q i := by
  have he : 32/A.R * (∑ k ∈ Finset.range i, 1/P.q k) ≤ mass P.q i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hh := Finset.mem_range.mp hk
    have hq : 32/A.R ≤ P.q k := (h k (by omega)).le
    have h4 : 4 ≤ P.q k := (show (4:ℝ) ≤ 5 by norm_num).trans
      (A.high.trans (v.2 k (by omega)).le)
    rw [← mul_div_assoc,mul_one]
    exact ((div_le_iff₀ (P.q_pos k)).mpr (by simpa using hq : 32/A.R ≤ 1*P.q k)).trans (log_four h4)
  linarith [(le_abs_self _).trans (scale_log e hi hn),Real.log_nonneg (P.q_one 0)]

end LeanLibrary.CopyLogScale
