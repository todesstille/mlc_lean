module

public import LeanLibrary.ComplexDynamics.LevelDebits.Result

/-! Part II, §3.2. Select a quantitative predecessor at a drop. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DropPredecessors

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

/-- A set of indices in an interval of L steps, endpoints as in §3. -/
theorem before_card (hL : 0 ≤ L) (h : ∀ i ∈ F, i < j ∧ (j:ℝ)-i ≤ L) :
    (F.card:ℝ) ≤ L := by
  have he : F ⊆ Finset.Ico (j-⌊L⌋₊) j := by
    intro i hi
    obtain ⟨hl,hd⟩ := h i hi
    have hb : j-i ≤ ⌊L⌋₊ := Nat.le_floor (by rwa [Nat.cast_sub hl.le])
    exact Finset.mem_Ico.mpr ⟨by omega,hl⟩
  have hm := Finset.card_le_card he
  rw [Nat.card_Ico] at hm
  exact (show (F.card:ℝ) ≤ (⌊L⌋₊:ℝ) by exact_mod_cast (show F.card ≤ ⌊L⌋₊ by omega)).trans
    (Nat.floor_le hL)

theorem after_card (hL : 0 ≤ L) (h : ∀ j ∈ F, i < j ∧ (j:ℝ)-i ≤ L) :
    (F.card:ℝ) ≤ L := by
  have he : F ⊆ Finset.Ioc i (i+⌊L⌋₊) := by
    intro j hj
    obtain ⟨hl,hd⟩ := h j hj
    have hb : j-i ≤ ⌊L⌋₊ := Nat.le_floor (by rwa [Nat.cast_sub hl.le])
    exact Finset.mem_Ioc.mpr ⟨hl,by omega⟩
  have hm := Finset.card_le_card he
  rw [Nat.card_Ioc,Nat.add_sub_cancel_left] at hm
  exact (show (F.card:ℝ) ≤ (⌊L⌋₊:ℝ) by exact_mod_cast hm).trans (Nat.floor_le hL)

theorem absorb (C : ℝ) (ha : α < ρ) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x * x^α ≤ x^ρ := by
  have hp : 0 < |C|+1 := by positivity
  have hs := (isLittleO_log_rpow_atTop (sub_pos.mpr ha)).def (inv_pos.mpr hp)
  filter_upwards [hs,eventually_ge_atTop (1:ℝ)] with x hx h1
  have h0 := zero_lt_one.trans_le h1
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg h1),
    abs_of_nonneg (Real.rpow_nonneg h0.le _)] at hx
  rw [← div_eq_inv_mul,le_div_iff₀ hp] at hx
  rw [← le_div_iff₀ (Real.rpow_pos_of_pos h0 α),← Real.rpow_sub h0]
  exact (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith : |C| ≤ |C|+1))
    (Real.log_nonneg h1)).trans (by linarith)

theorem log_absorb (C : ℝ) (ha : 0 < ρ) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ≤ x^ρ := by
  simpa only [Real.rpow_zero,mul_one] using absorb C ha

theorem linear_absorb (C : ℝ) (ha : α < 1) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x * x^α ≤ x := by
  simpa only [Real.rpow_one] using absorb C ha

end LeanLibrary.DropPredecessors
