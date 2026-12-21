module

public import LeanLibrary.ComplexDynamics.TerminalPath.Path

/-! TerminalPath — Walk. -/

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

theorem Path.walk (h : Path A P n m p₀ v) (hc : 0 < C) (hd : 0 < δ)
    (ht : Transfers A Q δ C) (hv : Valid A P n) (hq : High Q P.angle n)
    (hg : hurdle C δ * total v m ≤ P.q n) (hs : Rlast P (p₀ m) n ≤ 8/P.q n)
    (hi : i ≤ m) : Related P (p₀ i) (p₀ m) n
      (C*((∑ l ∈ Finset.range m, v l) - ∑ l ∈ Finset.range i, v l)) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    intro x hx
    exact ⟨x,hx,by simp⟩
  | of_succ i hi ih =>
    have he := h.radius hc hg hs hi ih
    have hh : 16*(1/δ)*v i ≤ P.q n := by
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num))
        (h.le_total hi) (zero_le_one.trans (h.prices i hi)) (hurdle_pos hc δ).le).trans hg
    have hl : v i * Rlast P (p₀ (i+1)) n ≤ δ := by
      apply (mul_le_mul_of_nonneg_left he (zero_le_one.trans (h.prices i hi))).trans
      rw [← mul_div_assoc,div_le_iff₀ (P.q_pos _)]
      rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hd] at hh
      linarith
    have hx := h.end_le (show i+1 ≤ m from hi)
    have hy := h.end_index
    have hb := ht hv hq (h.next _ hi) (by omega) (h.prices _ hi) (h.compare _ hi) hl
    have hw := hb.trans ih
    rw [Finset.sum_range_succ v i] at hw
    convert hw using 1
    ring

theorem pointwise (hx : x ≠ 0) (hy : y ≠ 0) (hz : 0 < Z)
    (hh : ‖x⁻¹-y⁻¹‖ ≤ D) (hl : ‖x‖ ≤ 16/Z) (hr : ‖y‖ ≤ 8/Z) :
    ‖x-y‖ ≤ 128*D/Z^2 := by
  have hd := (norm_nonneg _).trans hh
  rw [inv_sub_inv hx hy,norm_div,norm_mul,norm_sub_rev,
    div_le_iff₀ (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))] at hh
  exact (hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul hl hr (norm_nonneg y)
    (by positivity)) hd)).trans_eq (by ring)

def Centered (P : Plane) (i n : ℕ) (B : ℝ) :=
  ∀ x ∈ P.X i n, ‖lastLog P i n x - turnLog (P.angle n)‖ ≤ B/(P.q n)^2

theorem Path.finish (h : Path A P n m p₀ v) (hc : 0 < C) (hd : 0 < δ)
    (ht : Transfers A Q δ C) (hv : Valid A P n) (hq : High Q P.angle n)
    (hg : hurdle C δ * total v m ≤ P.q n) (hs : Rlast P (p₀ m) n ≤ 8/P.q n)
    (hb : 0 < B) (ha : Centered P (p₀ m) n B) :
    Rlast P 0 n ≤ 16/P.q n ∧ Centered P 0 n ((128*C+B)*total v m) := by
  have hw := h.walk hc hd ht hv hq hg hs (Nat.zero_le m)
  have hr := h.radius hc hg hs (Nat.zero_le m) hw
  rw [h.start] at hr hw
  rw [Finset.range_zero,Finset.sum_empty,sub_zero] at hw
  refine ⟨hr,?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := hw x hx
  have hh := pointwise (last_ne hx) (last_ne hy) (P.q_pos _)
    he ((last_le hx).trans hr) ((last_le hy).trans hs)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (lastLog P (p₀ m) n y) _).trans
  apply (add_le_add hh (ha y hy)).trans
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hp := le_mul_of_one_le_right hb.le h.one
  unfold total at *
  linarith

end LeanLibrary.TerminalPath
