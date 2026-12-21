module

public import LeanLibrary.ComplexDynamics.RelativeAccuracy.Result

/-! Part II, §4. Relative limit under the two small-loss tests. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CopyDiameterLimit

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

open LeanLibrary.RelativeAccuracy

variable {M : ℝ}

def meanLog (q : ℕ → ℝ) (n : ℕ) := mass q (n+1) / ((n:ℝ)+1)

theorem mean_cost :
    Tendsto (fun x : ℝ => Real.log (2+x)/x) atTop (𝓝 0) := by
  have hh : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  have he : Tendsto (fun x : ℝ => Real.log 3/x + Real.log x/x) atTop (𝓝 0) := by
    simpa only [zero_add] using
      (tendsto_const_nhds (x := Real.log 3) |>.div_atTop (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)).add hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hl := Real.log_le_log (by linarith : 0 < 2+x) (by linarith : 2+x ≤ 3*x)
  rw [Real.log_mul (by norm_num) (by linarith)] at hl
  rw [← add_div]
  exact div_le_div_of_nonneg_right hl (by linarith)

theorem mean_lower (hq : ∀ i, 4 ≤ q i) (n : ℕ) :
    (n:ℝ)+1 ≤ mass q (n+1) := by
  simpa only [Nat.cast_add,Nat.cast_one] using
    (mass_lower (q := q) (n := n+1) fun i _ => hq i)

theorem mass_pos (hq : ∀ i, 4 ≤ q i) (n : ℕ) : 0 < mass q (n+1) :=
  lt_of_lt_of_le (by positivity) (mean_lower hq n)

theorem mass_top (hq : ∀ i, 4 ≤ q i) :
    Tendsto (fun n => mass q (n+1)) atTop atTop :=
  tendsto_atTop_mono' atTop (Eventually.of_forall fun i =>
    (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans (mean_lower hq i))
    tendsto_natCast_atTop_atTop

theorem entropy_small (hq : ∀ i, 4 ≤ q i) (hg : Tendsto (meanLog q) atTop atTop) :
    Tendsto (fun n => entropy q n / mass q (n+1)) atTop (𝓝 0) := by
  have h1 (i) : 1 ≤ q i := by linarith [hq i]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (mean_cost.comp hg)
  · intro n
    exact div_nonneg (le_trans (by positivity) (entropy_lower h1 n)) (mass_pos hq n).le
  intro n
  have hh := mass_pos hq n
  have ht := mass_mono h1 (Nat.le_succ n)
  change entropy q n / mass q (n+1) ≤ Real.log (2+meanLog q n)/meanLog q n
  rw [meanLog,entropy,div_div_eq_mul_div,mul_comm (Real.log _)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.log_le_log
    (add_pos_of_pos_of_nonneg (by norm_num) (div_nonneg (mass_nonneg h1 n) (by positivity)))
    (add_le_add le_rfl (div_le_div_of_nonneg_right ht (by positivity)))) (by positivity)) hh.le

end LeanLibrary.CopyDiameterLimit
