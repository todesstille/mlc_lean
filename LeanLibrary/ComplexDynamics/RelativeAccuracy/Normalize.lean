module

public import LeanLibrary.ComplexDynamics.RelativeAccuracy.Remainder

/-! RelativeAccuracy — Normalize. -/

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

def constant (A : System) (κ K : ℝ) :=
  |Real.log (A.R/544)| + |Real.log (136*(2/κ))| + 3 +
    4*Real.log (1+8*(8*K/κ)) + 64/A.R

theorem constant_bounds (A : System) (hp : 0 < κ) (hk : 0 ≤ K) :
    0 < constant A κ K ∧ -constant A κ K ≤ Real.log (A.R/544) := by
  have hh := Real.log_nonneg (show 1 ≤ 1+8*(8*K/κ) from le_add_of_nonneg_right (by positivity))
  have hr := A.disk
  unfold constant
  constructor
  · positivity
  linarith [neg_le_abs (Real.log (A.R/544)), abs_nonneg (Real.log (136*(2/κ))),
    (by positivity : 0 < 64/A.R)]

theorem normalize (h : Location A P n d i T κ K ρ) (hd : 1 ≤ d)
    (hp : 0 < κ) (hk : 0 ≤ K) (e : Estimates P.sectors n s A.R A.E A.t) :
    let M := constant A κ K
    let x := Real.log (diam (levelLocus P.sectors n) / s (n+1))
    (-M) ≤ x ∧ x ≤ M * remainder P.q (span (4*K) ρ) ρ n := by
  obtain ⟨hl,hu⟩ := precision e h hd hp
  refine ⟨(constant_bounds A hp hk).2.trans hl,hu.trans ?_⟩
  let L := span (4*K) ρ
  let X := remainder P.q L ρ n
  let D := 8*K/κ
  have hn := (hd.trans h.cut.lower).trans h.cut.upper.le
  have hD : 0 ≤ D := by unfold D; positivity
  have h1 : 1 ≤ X := remainder_one P.q_one L ρ n
  have hx := zero_le_one.trans h1
  have ht := entropy_lower P.q_one n
  have hh := height_one P.q_one n
  have hg := Real.log_nonneg (P.q_one n)
  have he := delta_nonneg P.q_one L ρ n
  have h2 : entropy P.q n ≤ X := by unfold X remainder; linarith
  have hr : recips P.q i (n+1) ≤ 2*X := by
    have hc : ((n+1-i:ℕ):ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast Nat.sub_le (n+1) i
    linarith [recips_bound P.q_one i (n+1)]
  have hw := Real.log_nonneg (show 1 ≤ 1+8*D from le_add_of_nonneg_right (by positivity))
  have hb : Real.log (136*(2/κ)) ≤ |Real.log (136*(2/κ))| * X :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h1)
  have ha := mul_nonneg (abs_nonneg (Real.log (A.R/544))) hx
  have hf := mul_le_mul_of_nonneg_left hr (div_pos (by norm_num : (0:ℝ)<32) A.disk).le
  have hf' : 32/A.R * recips P.q i (n+1) ≤ 64/A.R * X := hf.trans_eq (by ring)
  have h3 : height P.q n + 2*delta P.q L ρ n + 2*Real.log (P.q n) +
      2*entropy P.q n ≤ 2*X := by unfold X remainder; linarith
  have hs := entropy_upper P.q_one hn hD
  have hv := mul_le_mul_of_nonneg_left h2 hw
  change _ ≤ constant A κ K * X
  unfold constant
  unfold D at hs hv
  unfold L at h3
  linarith

end LeanLibrary.RelativeAccuracy
