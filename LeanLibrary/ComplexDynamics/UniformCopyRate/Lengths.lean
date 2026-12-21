module

public import LeanLibrary.ComplexDynamics.UniformCopyRate.Rate

/-! UniformCopyRate — Lengths. -/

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

/-- The height thresholds may be unrelated. Only a fixed finite set
of heights enters this uniform estimate. -/
def Short (d : ℕ) (Q B : ℝ) :=
  ∀ {P : Plane} {n}, n ≤ d → Signed P.angle n → High Q P.angle n →
    diam (levelLocus P.sectors n) ≤ B/(P.q 0 * (chainPeriod P.angle (n+1):ℝ)^2)

theorem short_constants (d : ℕ) (h : ∀ i ≤ d, Size i) :
    ∃ Q B : ℝ, 0 < B ∧ Short d Q B := by
  induction d with
  | zero =>
    obtain ⟨Q,B,hb,g⟩ := h 0 le_rfl
    refine ⟨Q,B,hb,?_⟩
    intro P n hn hs hq
    have := Nat.eq_zero_of_le_zero hn
    subst n
    exact g P.main hs hq P.sectors
  | succ d ih =>
    obtain ⟨Q,B,hb,g⟩ := h (d+1) le_rfl
    obtain ⟨Q',B',_,g'⟩ := ih (fun i hi => h i (by omega))
    refine ⟨max Q Q',max B B',hb.trans_le (le_max_left ..),?_⟩
    intro P n hn hs hq
    have hp := P.q_pos 0
    rcases lt_or_eq_of_le hn with hh|rfl
    · exact (g' (by omega : n ≤ d) hs (fun i hi =>
        (le_max_right ..).trans_lt (hq i hi))).trans
        (div_le_div_of_nonneg_right (le_max_right ..) (by positivity))
    exact (g P.main hs (fun i hi => (le_max_left ..).trans_lt (hq i hi)) P.sectors).trans
      (div_le_div_of_nonneg_right (le_max_left ..) (by positivity))

theorem sizes (h : ∀ i, 0 < i → i ≤ d → LeanLibrary.FiniteLimbScale.RotationUpper i 1) :
    ∀ i ≤ d, Size i := by
  intro i hi
  apply size_of_bound
  apply LeanLibrary.PrimaryCascade.single_input
  cases i with
  | zero => exact LeanLibrary.FiniteLimbScale.upper LeanLibrary.SignedPrimarySize.first
  | succ i => exact h _ (by omega) hi

theorem short_log (h : Valid A P n) (e : Estimates P.sectors n s A.R A.E A.t)
    (hs : Short d Q B) (hb : 0 < B) (hn : n ≤ d) (hq : High Q P.angle n) :
    Real.log (diam (levelLocus P.sectors n)) ≤ Real.log B - 2*mass P.q (n+1) := by
  have hh := Real.log_le_log (diam_pos e le_rfl) (hs hn h.1 hq)
  have hp := period_pos P (n+1)
  have hg := P.q_pos 0
  rw [Real.log_div hb.ne' (by positivity),Real.log_mul hg.ne' (by positivity),
    Real.log_pow,period_log] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith [Real.log_nonneg (P.q_one 0)]

def allowance (A : System) (B κ : ℝ) :=
  max (Real.log B) (max (Real.log (multiplier A)) (Real.log (136*(2/κ)) + Real.log 35))

theorem long_rate (h : Valid A P n) (e : Estimates P.sectors n s A.R A.E A.t)
    (hq : High (32/A.R) P.angle n) (g : Blocks A P n) (hs : AtDepth A d)
    (hd : 2 ≤ d) (hn : d < n) (hk : 1 ≤ K) (hr : ρ < 1) (hp : 0 < κ)
    (l : Location A P n d i T κ K ρ) (B : ℝ) :
    Real.log (diam (levelLocus P.sectors n)) ≤
      allowance A B κ - rate A K ρ * Real.sqrt (mass P.q (n+1)) := by
  unfold allowance
  rcases le_total (factor A * (chainPeriod P.angle n:ℝ)^2) (P.q n) with hj|hj
  · apply (long_log h e hq g hs hd hn hj).trans
    apply sub_le_sub ((le_max_left ..).trans (le_max_right ..))
    linarith [rate_basic h K ρ,mass_one h le_rfl]
  · have hi := hd.trans l.cut.lower
    apply (located_upper h hq e (by omega) l.cut.upper.le l.read (by positivity) l.rate).trans
    exact sub_le_sub ((le_max_right ..).trans (le_max_right ..)) (rate_prefix h l hk hr hj)

end LeanLibrary.UniformCopyRate
