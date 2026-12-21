module

public import LeanLibrary.ComplexDynamics.BoundedDropMass.Result

/-! Part II Appendix A. Relative error under bounded drops and arbitrary upward jumps. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BoundedDropAccuracy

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
variable {L M G Z D μ ρ κ T K α : ℝ} {l : ℕ}

open LeanLibrary.TerminalReciprocals

open LeanLibrary.TerminalTransfer

variable {p₀ : ℕ → ℕ} {v : ℕ → ℝ} {m : ℕ} {s : ℕ → ℝ}

open LeanLibrary.TerminalPath

open LeanLibrary.DropCover LeanLibrary.CopyLogScale

open LeanLibrary.LargeLastJump

open LeanLibrary.LevelDebits LeanLibrary.DropPredecessors LeanLibrary.RelativeAccuracy
open LeanLibrary.UniformCopyRate LeanLibrary.CopyDiameterLimit LeanLibrary.LastBlockJump
variable {q : ℕ → ℝ}

open LeanLibrary.LastJumpAccuracy

open LeanLibrary.DropMass
variable {f : ℕ → ℝ} {u : ℕ}

open LeanLibrary.BoundedDropMass

/-- Multiplicative constants in the final bound will be independent of
the length of the final window. -/
def slope (A : System) (D ρ K κ : ℝ) :=
  2*cost D ρ (8*K/κ)+32/A.R

theorem slope_pos (A : System) (hD : 1 ≤ D) (hk : 1 ≤ K) (hp : 0 < κ) (ρ : ℝ) :
    0 < slope A D ρ K κ := by
  have hh := cost_pos hD (by positivity : 0 ≤ 8*K/κ) ρ
  have hr := A.disk
  unfold slope
  positivity

theorem raw (h : Valid A P n) (e : Estimates P.sectors n s A.R A.E A.t)
    (g : Terminal A P n d i T κ K α ρ C) (hd : 1 ≤ d) (hp : 0 < κ) (hk : 1 ≤ K)
    (hl : 0 ≤ ρ) (hr : ρ < 1) (hD : 1 ≤ D) (hdrop : Drops P.q D (n+1)) :
    Real.log (diam (levelLocus P.sectors n) / s (n+1)) ≤
      Real.log (136*(2/κ)) + Real.log D +
      slope A D ρ K κ * ((n:ℝ)+1) + 3*Real.log (P.q n) := by
  have hi := g.cut.upper
  have hh (j) (hj : j < n) : 4 ≤ P.q j :=
    (show (4:ℝ) ≤ 5 by norm_num).trans (A.high.trans (h.2 _ hj.le).le)
  have he := linear (q := P.q) (D := D) (n := n)
    (fun a b ha hb => hdrop a b ha (by omega)) hD P.q_one hl hr g.pred
    g.budget.nonneg g.budget.total hh hi (by omega)
  have hs := Real.log_le_log (P.q_pos i) (hdrop i n hi.le (by omega))
  rw [Real.log_mul (zero_lt_one.trans_le hD).ne' (P.q_pos _).ne'] at hs
  have ht := recips_bound P.q_one i (n+1)
  have hb : ((n+1-i:ℕ):ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast Nat.sub_le (n+1) i
  have hc := mul_le_mul_of_nonneg_left (ht.trans hb) (div_pos (by norm_num : (0:ℝ)<32) A.disk).le
  apply (relative_raw e (hd.trans g.cut.lower) hi g.read (by positivity) g.rate).trans
  unfold slope
  linarith [cost_pos hD (by positivity : 0 ≤ 8*K/κ) ρ]

/-- Every last-window choice saves the logarithm of the terminal
denominator. The price is at most 9/2 times the first logarithm in
the window, with a window-dependent additive constant. -/
theorem move (g : Inputs A d B) (h : Valid A P n) (e : Estimates P.sectors n s A.R A.E A.t)
    (z : Terminal A P n d i T κ K α ρ C) (hd : 1 ≤ d) (hp : 0 < κ) (hk : 1 ≤ K)
    (hl : 0 ≤ ρ) (hr : ρ < 1) (hD : 1 ≤ D) (hdrop : Drops P.q D (n+1))
    (hj : Jump A Q G m Z M) (he : b+m = n) (hq : High Q P.angle n)
    (hz : High Z (P.drop b).angle m) (hm : 0 < M) (hg : 0 < G) :
    Real.log (diam (levelLocus P.sectors n) / s (n+1)) ≤
      (slope A D ρ K κ + 3)*((n:ℝ)+1) + (9/2)*Real.log (P.q b) +
        (max (Real.log M) (Real.log (136*(2/κ)) + 3*Real.log G) + 6*Real.log D) := by
  have hb : b ≤ n := by omega
  have hw := total_bounded P hb hD (fun i hi => hdrop i b hi (by omega))
  have hs := Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)+1)
  have hu := Real.log_nonneg (P.q_one b)
  have hv := Real.log_nonneg hD
  rcases le_total (G*W P b) (P.q n) with ha|ha
  · have hh := jump_log hj he h hq hz e (g.compare h) hm ha
    have hh' := mul_pos (slope_pos A hD hk hp ρ) (by positivity : 0 < (n:ℝ)+1)
    linarith [le_max_left (Real.log M) (Real.log (136*(2/κ)) + 3*Real.log G),
      (by positivity : 0 ≤ (n:ℝ))]
  have hh := Real.log_le_log (P.q_pos n) ha
  rw [Real.log_mul hg.ne' (zero_lt_one.trans_le (W_one P b)).ne'] at hh
  linarith [raw h e z hd hp hk hl hr hD hdrop,
    le_max_right (Real.log M) (Real.log (136*(2/κ)) + 3*Real.log G)]

end LeanLibrary.BoundedDropAccuracy
