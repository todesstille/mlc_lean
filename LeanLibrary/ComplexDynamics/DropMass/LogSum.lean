module

public import LeanLibrary.ComplexDynamics.DropCover.Result

/-! Part II, Lemma 3.3. Logarithmic mass retained at the last half-full mark. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DropMass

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

/-- Jensen with implicit padding by ones. The allowance X bounds the
sum on F, not the padded sum. -/
theorem padded {X : ℝ} (hn : 0 < n) (hc : F.card ≤ n)
    (hq : ∀ i, 1 ≤ q i) (hX : ∑ i ∈ F, q i ≤ X) :
    ∑ i ∈ F, Real.log (q i) ≤ n * Real.log (1 + X/n) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hx : 0 ≤ X := (Finset.sum_nonneg fun i _ => zero_le_one.trans (hq i)).trans hX
  let a := 1 + X/(n:ℝ)
  have ha : 0 < a := by unfold a; positivity
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [Real.log_inv] at he
  have hp : 0 ≤ Real.log a + a⁻¹ - 1 := by linarith
  have hl (i : ℕ) (_hi : i ∈ F) :
      Real.log (q i) ≤ (Real.log a + a⁻¹ - 1) + (q i - 1)/a := by
    have hh := zero_lt_one.trans_le (hq i)
    have ht := Real.log_le_sub_one_of_pos (div_pos hh ha)
    rw [Real.log_div hh.ne' ha.ne'] at ht
    rw [sub_div,one_div]
    linarith
  have hh := Finset.sum_le_sum hl
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_div,
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  have hb : (∑ i ∈ F, q i) - F.card ≤ X := by
    linarith [(show 0 ≤ (F.card:ℝ) by positivity)]
  have heq : X/a = (n:ℝ)*(1-a⁻¹) := by
    rw [div_eq_iff ha.ne']
    calc
      X = (n:ℝ)*(a-1) := by unfold a; field_simp; ring
      _ = _ := by field_simp
  exact hh.trans ((add_le_add (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hc : (F.card:ℝ) ≤ n) hp) (div_le_div_of_nonneg_right hb ha.le)).trans_eq
    (by rw [heq]; change _ = (n:ℝ)*Real.log a; ring))

theorem mass_nonneg (hq : ∀ i, 1 ≤ q i) (n : ℕ) : 0 ≤ mass q n :=
  Finset.sum_nonneg fun i _ => Real.log_nonneg (hq i)

theorem mass_lower (hh : ∀ i < n, 4 ≤ q i) : (n:ℝ) ≤ mass q n := by
  have he := Finset.sum_le_sum (s := Finset.range n) fun i hi => log_four (hh i (Finset.mem_range.mp hi))
  simpa only [mass,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using he

theorem mass_mono (hq : ∀ i, 1 ≤ q i) : Monotone (mass q) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
    (fun l _ _ => Real.log_nonneg (hq l))

end LeanLibrary.DropMass
