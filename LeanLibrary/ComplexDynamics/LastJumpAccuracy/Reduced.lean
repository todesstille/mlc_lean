module

public import LeanLibrary.ComplexDynamics.LargeLastJump.Result

/-! Part II Appendix A. Eliminate the last logarithm from relative accuracy. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LastJumpAccuracy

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
variable {L M G Z D μ ρ κ T α : ℝ} {l : ℕ}

open LeanLibrary.TerminalReciprocals

open LeanLibrary.TerminalTransfer

variable {p₀ : ℕ → ℕ} {v : ℕ → ℝ} {m : ℕ} {s : ℕ → ℝ}

open LeanLibrary.TerminalPath

open LeanLibrary.DropCover LeanLibrary.CopyLogScale

open LeanLibrary.LargeLastJump

open LeanLibrary.LevelDebits LeanLibrary.DropPredecessors LeanLibrary.RelativeAccuracy
open LeanLibrary.UniformCopyRate LeanLibrary.CopyDiameterLimit LeanLibrary.LastBlockJump
variable {q : ℕ → ℝ}

/-- The extra threshold for a fixed length can be recovered from
the finite-height part of the inputs of Theorem A. -/
theorem start_again (g : Inputs A d B) (hd : 0 < d) : Start d := by
  apply of_size hd
  refine ⟨A.Q,B,g.positive,?_⟩
  intro θ H r h hs hq S
  exact g.short (P := ⟨θ,H,r,h,S⟩) le_rfl hs hq

theorem single_cost (g : Blocks A P n) : Singles P n A.C := by
  intro i j hi hj
  rw [← weight_one]
  exact g (Nat.lt_succ_self i) hi hj

theorem tail_high (hq : High Q P.angle n) (he : b+d = n) :
    High Q (P.drop b).angle d := by
  intro i hi
  rw [P.angle_drop]
  exact hq _ (by omega)

theorem jump_log (hj : Jump A Q C d Z M) (he : b+d = n) (hv : Valid A P n)
    (hq : High Q P.angle n) (hz : High Z (P.drop b).angle d)
    (e : Estimates P.sectors n s A.R A.E A.t) (g : Blocks A P n)
    (hm : 0 < M) (h : C*W P b ≤ P.q n) :
    Real.log (diam (levelLocus P.sectors n) / s (n+1)) ≤
      Real.log M + Real.log (W P b) := by
  have hh := hj he hv hq hz e (single_cost g) h
  have hp := e.positive (n+1) (by omega) le_rfl
  have hw := zero_lt_one.trans_le (W_one P b)
  rw [← Real.log_mul hm.ne' hw.ne']
  exact Real.log_le_log (div_pos (diam_pos e le_rfl) hp) ((div_le_iff₀ hp).mpr hh)

def reduced (q : ℕ → ℝ) (L ρ : ℝ) (n : ℕ) :=
  height q n + delta q L ρ n + entropy q n

theorem reduced_one (hq : ∀ i, 1 ≤ q i) (L ρ : ℝ) (n : ℕ) :
    1 ≤ reduced q L ρ n := by
  unfold reduced
  linarith [height_one hq n,delta_nonneg hq L ρ n,entropy_lower hq n,
    (by positivity : 0 ≤ (n:ℝ))]

theorem total_reduced (P : Plane) (hb : b < n) (L ρ : ℝ) :
    Real.log (W P b) ≤ 2*reduced P.q L ρ n := by
  apply (total_height P hb).trans
  unfold reduced
  linarith [height_one P.q_one n,delta_nonneg P.q_one L ρ n,entropy_lower P.q_one n,
    Real.log_le_sub_one_of_pos (show (0:ℝ) < n+1 by positivity)]

end LeanLibrary.LastJumpAccuracy
