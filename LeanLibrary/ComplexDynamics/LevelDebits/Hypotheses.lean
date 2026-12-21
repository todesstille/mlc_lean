module

public import LeanLibrary.ComplexDynamics.TruncatedMarks.Result

/-! Part II, §3. Distant losses, the near sum and the last half-full entry. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LevelDebits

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

/-- The subscript i corresponds to the step from plane i+1 to i.
The index of the last denominator is n. The repelling part ends at n-1. -/
def pairSum (q : ℕ → ℝ) (i : ℕ) := q i + q (i+1)
def ell (q : ℕ → ℝ) (i : ℕ) := 1 + Real.log (pairSum q i)
def mass (q : ℕ → ℝ) (n : ℕ) := ∑ j ∈ Finset.range n, Real.log (q j)

/-- Hypothesis (A) in just the needed range, with a free exponent. -/
def Near (q : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (n d : ℕ) (K C α : ℝ) :=
  ∀ i j, i+1+d ≤ j → j < n → (j:ℝ) - (i+1:ℕ) < K*ell q i →
    v (i+1) j - C*(pairSum q i)^α ≤ v i j

/-- Hypothesis (B) is a signed sum over all nonempty distant intervals.
We use the half-open interval from l to m. -/
def Far (q : ℕ → ℝ) (y : ℕ → ℕ → ℝ) (n d : ℕ) (K : ℝ) :=
  ∀ i l m, i+1+d ≤ l → l < m → m ≤ n → K*ell q i ≤ (l:ℝ) - (i+1:ℕ) →
    ∑ j ∈ Finset.Ico l m, (y (i+1) j - y i j) ≤ K*ell q i

def nearSet (q : ℕ → ℝ) (d : ℕ) (K : ℝ) (j : ℕ) :=
  (Finset.range (j-d)).filter fun i => (j:ℝ) - (i+1:ℕ) < K*ell q i

def farSet (q : ℕ → ℝ) (d : ℕ) (K : ℝ) (j : ℕ) :=
  (Finset.range (j-d)).filter fun i => K*ell q i ≤ (j:ℝ) - (i+1:ℕ)

theorem mem_near : i ∈ nearSet q d K j ↔ i+1+d ≤ j ∧ (j:ℝ) - (i+1:ℕ) < K*ell q i := by
  simp only [nearSet,Finset.mem_filter,Finset.mem_range]
  exact and_congr_left' (by omega)

theorem mem_far : i ∈ farSet q d K j ↔ i+1+d ≤ j ∧ K*ell q i ≤ (j:ℝ) - (i+1:ℕ) := by
  simp only [farSet,Finset.mem_filter,Finset.mem_range]
  exact and_congr_left' (by omega)

def farDebit (q : ℕ → ℝ) (y : ℕ → ℕ → ℝ) (d : ℕ) (K κ : ℝ) (j : ℕ) :=
  2/κ * ∑ i ∈ farSet q d K j, loss y (i+1) j

theorem debit_nonneg (hk : 0 < κ) : 0 ≤ farDebit q y d K κ j :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_max_left ..)

theorem ell_pos (hq : ∀ i, 1 ≤ q i) (i : ℕ) : 0 < ell q i := by
  have hh : 1 ≤ pairSum q i := by unfold pairSum; linarith [hq i,hq (i+1)]
  exact add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg hh)

end LeanLibrary.LevelDebits
