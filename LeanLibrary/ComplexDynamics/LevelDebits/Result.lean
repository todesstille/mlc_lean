module

public import LeanLibrary.ComplexDynamics.LevelDebits.Total

/-! LevelDebits — Result. -/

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

/-- f is measured in units of denominators, not in units of y. -/
structure Budget (q f : ℕ → ℝ) (u n d : ℕ) (K α c D : ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ f j
  total : ∑ j ∈ Finset.Ico u n, f j ≤ D*mass q n
  split : ∀ j, u ≤ j → j < n → q j ≤ f j + c*∑ i ∈ nearSet q d K j, (pairSum q i)^α

/-- Lemma 3.1 on physical copies. The estimate on the distant interval
is used once per straightening. -/
theorem debit (h : Settings A P n T κ) (s : AtDepth A d) (hd : 1 ≤ d) (hn : d < n)
    (hc : 0 ≤ C) (hk : 0 ≤ K) (g : Near P.q (U P n) n d K C α)
    (f : Far P.q (row P n T κ) n d K) :
    ∃ J, Cut P.q κ (row P n T κ) n d J ∧
      (P.rad 0 J n ≤ A.t ∧ P.rad 0 J n ≤ (2/κ)/P.q J) ∧
      Budget P.q (farDebit P.q (row P n T κ) d K κ) (J+1) n d K α (2/κ*C) (8*K/κ) := by
  obtain ⟨J,hJ⟩ := cut h s hn
  have hh (i : ℕ) (hi : i < n) : 4 ≤ P.q i :=
    (show (4:ℝ) ≤ 5 by norm_num).trans (A.high.trans (h.valid.2 i hi.le).le)
  refine ⟨J,hJ,h.detect hJ.upper.le hJ.half,fun _ => debit_nonneg h.pos,
    f.total h.shape hk h.pos P.q_one hh hd (J+1),?_⟩
  intro j hj hj'
  exact g.split P.q_one hc h.pos hj' (h.seed s (hJ.lower.trans (by omega)) hj'.le)
    (hJ.low j hj hj')

end LeanLibrary.LevelDebits
