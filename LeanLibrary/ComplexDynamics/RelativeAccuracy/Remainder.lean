module

public import LeanLibrary.ComplexDynamics.UniformCopyRate.Result

/-! Part II, Theorem B. Uniform relative accuracy and a limit for the logarithmic diameter. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RelativeAccuracy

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

open LeanLibrary.UniformCopyRate

/-- The nonlocal term in the error. n+1 is the full word length. -/
def entropy (q : ℕ → ℝ) (n : ℕ) :=
  ((n:ℝ)+1) * Real.log (2+mass q n/((n:ℝ)+1))

def remainder (q : ℕ → ℝ) (L ρ : ℝ) (n : ℕ) :=
  height q n + Real.log (q n) + delta q L ρ n + entropy q n

theorem half_log_two : 1/2 ≤ Real.log 2 := by
  have hh := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at hh
  linarith

theorem entropy_lower (hq : ∀ i, 1 ≤ q i) (n : ℕ) :
    ((n:ℝ)+1)/2 ≤ entropy q n := by
  have hh := half_log_two.trans (Real.log_le_log (by norm_num)
    (le_add_of_nonneg_right (div_nonneg (mass_nonneg hq n)
      (by positivity : 0 ≤ (n:ℝ)+1))))
  unfold entropy
  linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (n:ℝ)+1)]

theorem entropy_upper (hq : ∀ i, 1 ≤ q i) (hn : 0 < n) (hd : 0 ≤ D) :
    n * Real.log (1 + 4*D*mass q n/n) ≤
      (2*Real.log (1+8*D)+1)*entropy q n := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' := zero_lt_one.trans_le hp
  have hm := mass_nonneg hq n
  let z := mass q n/((n:ℝ)+1)
  have hz : 0 ≤ z := by unfold z; positivity
  have he : mass q n/n ≤ 2*z := by
    unfold z
    rw [← mul_div_assoc,div_le_div_iff₀ hn' (by positivity)]
    nlinarith
  have hs : 1+4*D*mass q n/n ≤ (1+8*D)*(2+z) := by
    rw [mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*D)]
  have hg := Real.log_le_log (by positivity) hs
  rw [Real.log_mul (by positivity) (by positivity)] at hg
  have hh := Real.log_nonneg (show 1 ≤ 2+z by linarith)
  have h1 := Real.log_nonneg (show 1 ≤ 1+8*D by linarith)
  have ha := mul_le_mul_of_nonneg_left hg hn'.le
  have hb : (n:ℝ) ≤ 2*entropy q n := by linarith [entropy_lower hq n]
  have hc : entropy q n = ((n:ℝ)+1) * Real.log (2+z) := rfl
  linarith [mul_le_mul_of_nonneg_right hb h1]

theorem remainder_one (hq : ∀ i, 1 ≤ q i) (L ρ : ℝ) (n : ℕ) : 1 ≤ remainder q L ρ n := by
  unfold remainder
  linarith [height_one hq n,Real.log_nonneg (hq n),delta_nonneg hq L ρ n,entropy_lower hq n,
    (by positivity : 0 ≤ (n:ℝ))]

end LeanLibrary.RelativeAccuracy
