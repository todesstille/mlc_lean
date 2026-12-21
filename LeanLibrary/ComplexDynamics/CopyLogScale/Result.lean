module

public import LeanLibrary.ComplexDynamics.CopyLogScale.Telescope

/-! CopyLogScale — Result. -/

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

theorem located_upper (v : Valid A P n) (h : High (32/A.R) P.angle n)
    (e : Estimates P.sectors n s A.R A.E A.t)
    (hi : 0 < i) (hn : i ≤ n) (hr : P.rad 0 i n ≤ A.t)
    (ha : 0 < a) (hc : P.rad 0 i n ≤ a / P.q i) :
    Real.log (diam (levelLocus P.sectors n)) ≤
      Real.log (136*a) + Real.log 35 - mass P.q (i+1) := by
  rw [mass_succ]
  linarith [located_log e hi hn hr ha hc,scale_upper v h e hi (by omega)]

/-- The coefficient of the logarithm at the cut is one, including
when i=n-1 and the intervening sum is empty. -/
theorem relative_raw (e : Estimates P.sectors n s A.R A.E A.t)
    (hi : 0 < i) (hn : i < n) (hr : P.rad 0 i n ≤ A.t)
    (ha : 0 < a) (hc : P.rad 0 i n ≤ a / P.q i) :
    Real.log (diam (levelLocus P.sectors n) / s (n+1)) ≤
      Real.log (136*a) + Real.log (P.q i) + 2*(mass P.q n - mass P.q (i+1)) +
        2*Real.log (P.q n) + 32/A.R*recips P.q i (n+1) := by
  have hh := (le_abs_self _).trans (telescope e hi (by omega : i ≤ n+1) le_rfl)
  rw [mass_succ] at hh
  rw [Real.log_div (diam_pos e le_rfl).ne' (e.positive _ (by omega) le_rfl).ne',mass_succ P.q i]
  linarith [located_log e hi hn.le hr ha hc]

/-- Useful even before normalizing the constants into big-O form. -/
theorem precision (e : Estimates P.sectors n s A.R A.E A.t)
    (h : Location A P n d i T κ K ρ) (hd : 1 ≤ d) (hk : 0 < κ) :
    let L := span (4*K) ρ
    let D := 8*K/κ
    Real.log (A.R/544) ≤ Real.log (diam (levelLocus P.sectors n) / s (n+1)) ∧
    Real.log (diam (levelLocus P.sectors n) / s (n+1)) ≤
      Real.log (136*(2/κ)) + (height P.q n-1) + 2*delta P.q L ρ n +
        2*(n:ℝ)*Real.log (1 + 4*D*mass P.q n/n) +
        2*Real.log (P.q n) + 32/A.R*recips P.q i (n+1) := by
  refine ⟨relative_lower e le_rfl,?_⟩
  apply (relative_raw e (hd.trans h.cut.lower) h.cut.upper h.read (by positivity) h.rate).trans
  linarith [h.kept.precise h.cut.upper,log_le_height (q := P.q) h.cut.upper]

end LeanLibrary.CopyLogScale
