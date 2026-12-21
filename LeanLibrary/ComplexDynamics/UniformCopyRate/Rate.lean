module

public import LeanLibrary.ComplexDynamics.LastBlockJump.Result

/-! Part II, Theorem A. Combining the cut and the last denominator. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.UniformCopyRate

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

open LeanLibrary.CopyLogScale

open LeanLibrary.LastBlockJump

/-- The non-jump case. A unit of prefix mass absorbs the fixed
logarithmic threshold. -/
def squareFactor (A : System) (K ρ : ℝ) :=
  3*(2 + 16*span (4*K) ρ) + Real.log (factor A)

theorem squareFactor_pos (A : System) (hk : 1 ≤ K) (hr : ρ < 1) :
    0 < squareFactor A K ρ := by
  have hh : 0 ≤ span (4*K) ρ := div_nonneg (by linarith) (by linarith)
  unfold squareFactor
  linarith [Real.log_nonneg (factor_one A)]

def rate (A : System) (K ρ : ℝ) := min (1/2) (Real.sqrt (squareFactor A K ρ))⁻¹

theorem rate_pos (A : System) (hk : 1 ≤ K) (hr : ρ < 1) : 0 < rate A K ρ :=
  lt_min (by norm_num) (inv_pos.mpr (Real.sqrt_pos.mpr (squareFactor_pos A hk hr)))

theorem mass_one (h : Valid A P n) (hi : i ≤ n) : 1 ≤ mass P.q (i+1) := by
  have hh := mass_lower (q := P.q) (n := i+1) fun k hk =>
    (by norm_num : (4:ℝ) ≤ 5).trans (A.high.trans (h.2 k (by omega)).le)
  exact (by exact_mod_cast (show 1 ≤ i+1 by omega) : (1:ℝ) ≤ ↑(i+1)).trans hh

theorem rate_basic (h : Valid A P n) (K ρ : ℝ) :
    rate A K ρ * Real.sqrt (mass P.q (n+1)) ≤ 1/2*mass P.q (n+1) := by
  have hp := mass_one h le_rfl
  have hh := (Real.sqrt_le_left (zero_le_one.trans hp)).mpr
    (by nlinarith : mass P.q (n+1) ≤ mass P.q (n+1)^2)
  exact mul_le_mul (min_le_left ..) hh (Real.sqrt_nonneg _) (by norm_num)

theorem rate_prefix (h : Valid A P n) (l : Location A P n d i T κ K ρ)
    (hk : 1 ≤ K) (hr : ρ < 1)
    (hg : P.q n ≤ factor A * (chainPeriod P.angle n:ℝ)^2) :
    rate A K ρ * Real.sqrt (mass P.q (n+1)) ≤ mass P.q (i+1) := by
  have hp := period_pos P n
  have hf := zero_lt_one.trans_le (factor_one A)
  have he := Real.log_le_log (P.q_pos n) hg
  rw [Real.log_mul hf.ne' (by positivity),Real.log_pow,period_log] at he
  norm_num only [Nat.cast_ofNat] at he
  have hm := mass_one h l.cut.upper.le
  have hh : mass P.q (n+1) ≤ squareFactor A K ρ * (mass P.q (i+1))^2 := by
    rw [mass_succ,squareFactor]
    have hl := le_mul_of_one_le_right (Real.log_nonneg (factor_one A))
      (show 1 ≤ (mass P.q (i+1))^2 by nlinarith)
    linarith [l.square]
  have hc := Real.sqrt_pos.mpr (squareFactor_pos A hk hr)
  have ht := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_mul (squareFactor_pos A hk hr).le,Real.sqrt_sq (by linarith)] at ht
  apply (mul_le_mul_of_nonneg_right (min_le_right ..) (Real.sqrt_nonneg _)).trans
  rw [← div_eq_inv_mul,div_le_iff₀ hc,mul_comm]
  exact ht

end LeanLibrary.UniformCopyRate
