module

public import LeanLibrary.ComplexDynamics.CopyLogScale.Result

/-! Part II, §§2.3 and 3.4. One comparison across a long block at the penultimate mark. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LastBlockJump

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

theorem overhead_pos (A : System) : 0 < overhead A.C := by
  have hc := A.one
  unfold overhead price
  positivity

theorem center_bound (h : Valid A P n) (e : Estimates P.sectors n s A.R A.E A.t)
    (hi : 0 < b) (hb : b < j) (hn : j+1 ≤ n) (hw : 1 ≤ w)
    (g : Match P 0 b j n A.C w) (hr : P.rad b (j+1) n ≤ A.t)
    (ht : w*P.rad b (j+1) n/P.q j ≤ margin A.C A.t) :
    let r := P.rad b (j+1) n
    let B := overhead A.C / (P.q j)^2 * (r + min (w^2*r^2) (w*r))
    P.X 0 n ⊆ closedBall (P.root j) (68*s j*B) ∧ diam (P.X 0 n) ≤ 136*s j*B := by
  obtain ⟨hl,hm⟩ := h.centered hi hb hn hw g hr ht
  have hh := hl.trans (h.amp (show j ≤ n by omega))
  have hs := e.positive j (by omega) (by omega)
  cases j with
  | zero => omega
  | succ j =>
    intro r B
    have h1 : P.X 0 n ⊆ closedBall (P.root (j+1)) (68*s (j+1)*B) := by
      intro c hc
      exact mem_closedBall.mpr ((e.locate j n (by omega) le_rfl hh c hc).2.trans
        (mul_le_mul_of_nonneg_left (hm c hc).1 (by positivity)))
    have hp : 0 ≤ 68*s (j+1)*B :=
      dist_nonneg.trans (mem_closedBall.mp (h1 (copy_mem P.sectors n)))
    exact ⟨h1,(diam_mono h1 isBounded_closedBall).trans
      ((diam_closedBall hp).trans_eq (by ring))⟩

theorem period_mono (P : Plane) : Monotone (chainPeriod P.angle) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [P.main.2.periods]
  exact Nat.le_mul_of_pos_right _ (P.angle i).den_pos

theorem weight_period (P : Plane) (hb : b < n) :
    weight P 0 b ≤ (chainPeriod P.angle n:ℝ) := by
  have h1 : (1:ℝ) ≤ (chainPeriod P.angle b:ℝ) := by
    exact_mod_cast chain_positive P.angle b
  have h0 := zero_le_one.trans h1
  have he := (Real.sqrt_le_left h0).mpr (show (chainPeriod P.angle b:ℝ) ≤
    (chainPeriod P.angle b:ℝ)^2 by nlinarith)
  rw [weight,show chainPeriod P.angle 0 = 1 from rfl,Nat.cast_one,div_one]
  apply (mul_le_mul_of_nonneg_right he (P.q_pos _).le).trans
  unfold Plane.q
  exact_mod_cast (P.main.2.periods b).symm.le.trans (period_mono P hb)

end LeanLibrary.LastBlockJump
