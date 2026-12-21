module

public import LeanLibrary.ComplexDynamics.TruncatedMarks.Order

/-! TruncatedMarks — Parents. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TruncatedMarks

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

variable {T κ K : ℝ} {q : ℕ → ℝ} {u y : ℕ → ℕ → ℝ} {l m N : ℕ}

/-- The uniform large-denominator cutoff makes the coefficient 8
sufficient in the parent estimate of Part II (2.3). -/
theorem parent_radius (h : Valid A P n) (hi : i ≤ j) (hn : j+1 ≤ n)
    (hr : P.rad i (j+1) n ≤ A.t) : P.rad i j n ≤ 8 / P.q j := by
  have hh := h.tail (show i ≤ n by omega)
  obtain ⟨s,e⟩ := A.estimates hh.1 hh.2
  obtain ⟨x,hx,he⟩ := (greatest (P.drop i).main.2 (P.drop i).sectors
    (show j-i ≤ n-i by omega)).1
  unfold Plane.rad at hr ⊢
  rw [Nat.sub_add_comm hi] at hr
  have hd := (e.previous (j-i) (n-i) (by omega) le_rfl hr x hx).2.2.2
  have ha : (P.drop i).angle (j-i) = P.angle j := by
    rw [P.angle_drop,Nat.add_sub_of_le hi]
  simp only [ha] at hd
  have hl := (point_le (P.drop i).main.2 (show j-i+1 ≤ n-i by omega) hx).trans (hr.trans A.cap)
  have hq := P.q_pos j
  have h5 : 5 ≤ P.q j := A.high.trans (h.2 _ (by omega : j ≤ n)).le
  have hm : 4*‖log (levelMultiplier (P.drop i).sectors (j-i+1) x)‖ / P.q j ^ 2 ≤ 1 / P.q j := by
    rw [sq,← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hq).mpr (by linarith)) hq.le
  rw [← he]
  exact (norm_le_norm_sub_add _ (turnLog (P.angle j))).trans
    ((add_le_add (hd.trans hm) (unit_turn (h.1 j (by omega))).2).trans_eq
      (by unfold Plane.q; ring))

/-- The settings are chosen independently of the row and allow an
arbitrary shift threshold T above the common reading threshold. -/
structure Settings (A : System) (P : Plane) (n : ℕ) (T κ : ℝ) : Prop where
  valid : Valid A P n
  read : A.t⁻¹ ≤ T
  pos : 0 < κ
  small : 2*κ ≤ 1/8
  caps : ∀ j ≤ n, T ≤ κ*P.q j

def row (P : Plane) (n : ℕ) (T κ : ℝ) := entry P.q T κ (U P n)

theorem Settings.threshold (g : Settings A P n T κ) : 0 < T :=
  (inv_pos.mpr A.small).trans_le g.read

theorem Settings.full (g : Settings A P n T κ) (i : ℕ) (hj : j ≤ n)
    (hr : P.rad i j n ≤ 8 / P.q j) :
    row P n T κ i j = κ*P.q j := by
  have hu := (u_bound P i hj (by norm_num : (0:ℝ) < 8)).mpr hr
  have hs := mul_le_mul_of_nonneg_right g.small (P.q_pos j).le
  exact min_eq_left ((show κ*P.q j ≤ U P n i j-T by linarith [g.caps j hj]).trans
    (le_max_right ..))

theorem Settings.previous (g : Settings A P n T κ) (hi : i ≤ j) (hn : j+1 ≤ n)
    (hy : 0 < row P n T κ i (j+1)) :
    row P n T κ i j = κ*P.q j := by
  have ht : T < U P n i (j+1) := by
    have hh := hy.trans_le (min_le_right ..)
    exact sub_pos.mp (lt_of_not_ge (fun h => hh.not_ge (max_le le_rfl h)))
  exact g.full i (by omega) (parent_radius g.valid hi hn
    ((inv_le_inv₀ A.small (P.rad_pos i hn)).mp (g.read.trans ht.le)))

end LeanLibrary.TruncatedMarks
