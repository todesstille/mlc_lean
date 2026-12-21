module

public import LeanLibrary.ComplexDynamics.TerminalTransfer.Result

/-! Part II, Appendix A. Terminal iteration with a cumulative reciprocal budget. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TerminalPath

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
variable {x y a L M X Y : ℂ} {Z D μ : ℝ} {l : ℕ}

open LeanLibrary.TerminalReciprocals

open LeanLibrary.TerminalTransfer

variable {p₀ : ℕ → ℕ} {v : ℕ → ℝ} {m : ℕ} {s : ℕ → ℝ}

/-- The path may remove whole blocks with nonstandard weights. -/
structure Path (A : System) (P : Plane) (n m : ℕ) (p₀ : ℕ → ℕ) (v : ℕ → ℝ) : Prop where
  start : p₀ 0 = 0
  next : ∀ l < m, p₀ l < p₀ (l+1)
  end_index : p₀ m+1 < n
  prices : ∀ l < m, 1 ≤ v l
  compare : ∀ l < m, Match P (p₀ l) (p₀ (l+1)) (n-1) n A.C (v l)

def total (v : ℕ → ℝ) (m : ℕ) := 1 + ∑ l ∈ Finset.range m, v l

def hurdle (C δ : ℝ) := 16 * max C (1/δ)

theorem hurdle_pos (hc : 0 < C) (δ : ℝ) : 0 < hurdle C δ :=
  mul_pos (by norm_num) (hc.trans_le (le_max_left ..))

theorem Path.end_le (h : Path A P n m p₀ v) (hi : i ≤ m) : p₀ i ≤ p₀ m := by
  induction hi using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ i hi ih => exact (h.next _ hi).le.trans ih

theorem Path.partial (h : Path A P n m p₀ v) (hi : i ≤ m) :
    0 ≤ ∑ l ∈ Finset.range i, v l :=
  Finset.sum_nonneg fun l hl => zero_le_one.trans (h.prices l ((Finset.mem_range.mp hl).trans_le hi))

theorem Path.one (h : Path A P n m p₀ v) : 1 ≤ total v m :=
  le_add_of_nonneg_right (h.partial le_rfl)

theorem Path.le_total (h : Path A P n m p₀ v) (hi : i < m) : v i ≤ total v m :=
  (Finset.single_le_sum (f := v) (fun l hl => zero_le_one.trans (h.prices l (Finset.mem_range.mp hl)))
    (Finset.mem_range.mpr hi)).trans (le_add_of_nonneg_left zero_le_one)

theorem Path.radius (h : Path A P n m p₀ v) (hc : 0 < C)
    (hg : hurdle C δ * total v m ≤ P.q n) (hs : Rlast P (p₀ m) n ≤ 8/P.q n)
    (hi : i ≤ m) (g : Related P (p₀ i) (p₀ m) n
      (C*((∑ l ∈ Finset.range m, v l) - ∑ l ∈ Finset.range i, v l))) :
    Rlast P (p₀ i) n ≤ 16/P.q n := by
  have he := (u_bound P _ le_rfl (by norm_num : (0:ℝ) < 8)).mpr hs
  change P.q n/8 ≤ (Rlast P (p₀ m) n)⁻¹ at he
  have hh : 16*C*total v m ≤ P.q n :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num))
      (zero_le_one.trans h.one)).trans hg
  unfold total at hh
  apply (u_bound P _ le_rfl (by norm_num : (0:ℝ) < 16)).mp
  change P.q n/16 ≤ (Rlast P (p₀ i) n)⁻¹
  linarith [g.stay,mul_nonneg hc.le (h.partial hi)]

end LeanLibrary.TerminalPath
