module

public import LeanLibrary.ComplexDynamics.TransferLoss.Balance

/-! TransferLoss — Walk. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransferLoss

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

open LeanLibrary.SatelliteShrinking

variable {q D : ℕ → ℝ} {a : ℕ → ℕ} {u : ℕ → ℕ → ℝ} {m N : ℕ}

theorem walk (hb : 0 < B) (hq : ∀ i, 0 ≤ q i) (hp : Partition a m N)
    (r : Rules q D B a m N u) (hi : i ≤ m) :
    ∃ j, a i+3 ≤ j ∧ j ≤ N ∧ N ≤ j+(m-i) ∧ q j/(2*B) ≤ u (a i) j ∧
      balance q B N j (u (a i) j) ≤
        2*B*((∑ l ∈ Finset.range m, D l) - ∑ l ∈ Finset.range i, D l) := by
  have ha (j : ℕ) : q j/(2*B) ≤ q j/B :=
    div_le_div_of_nonneg_left (hq _) hb (by linarith)
  induction hi using Nat.decreasingInduction with
  | self =>
    refine ⟨N,hp.last,le_rfl,by omega,(ha N).trans r.base,?_⟩
    have hh : 2*q N - 2*B*u (a m) N ≤ 0 := by linarith [(div_le_iff₀ hb).mp r.base]
    simp [balance,max_eq_left hh]
  | of_succ i hi ih =>
    obtain ⟨j,hj,hN,hm,hu,hl⟩ := ih
    have he := hp.step i hi
    have hs := r.stay i hi j hj hN
    rw [Finset.sum_range_succ] at hl
    by_cases hw : q j/(2*B) ≤ u (a i) j
    · refine ⟨j,by omega,hN,by omega,hw,?_⟩
      linarith [stay_bound (N := N) (q := q) (j := j) hb.le (r.cost i hi) hs]
    · have hreset := r.reset i hi j hj hN hu
      refine ⟨j-1,by omega,by omega,by omega,(ha _).trans hreset,?_⟩
      linarith [drop_bound hb hN (by omega) hs (lt_of_not_ge hw) hreset]

/-- Every lost mark pays its full denominator. No multiplicity from the
number of positions in a removed block appears. -/
theorem count (hb : 0 < B) (hq : ∀ i, 0 ≤ q i) (hp : Partition a m N)
    (r : Rules q D B a m N u) :
    ∃ j, 3 ≤ j ∧ N-m ≤ j ∧ j ≤ N ∧ q j/(2*B) ≤ u 0 j ∧
      (∑ l ∈ Finset.Ico (j+1) (N+1), q l) ≤ 2*B*∑ l ∈ Finset.range m, D l := by
  obtain ⟨j,hj,hN,hm,hu,hl⟩ := walk hb hq hp r (Nat.zero_le m)
  simp only [hp.start,Finset.range_zero,Finset.sum_empty,sub_zero] at hu hl
  refine ⟨j,by omega,by omega,hN,hu,?_⟩
  exact (le_add_of_nonneg_right (le_max_left ..)).trans hl

end LeanLibrary.TransferLoss
