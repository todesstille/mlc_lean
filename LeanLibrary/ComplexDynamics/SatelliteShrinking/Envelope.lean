module

public import LeanLibrary.ComplexDynamics.SatelliteShrinking.Launch

/-! SatelliteShrinking — Envelope. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteShrinking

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

def maximum (P : Plane) (l : ℕ) : ℝ :=
  (Finset.range (l+1)).sup' ⟨l,Finset.mem_range.mpr (by omega)⟩ P.q

theorem le_maximum (P : Plane) (hi : i ≤ j) : P.q i ≤ maximum P j :=
  Finset.le_sup' P.q (Finset.mem_range.mpr (by omega))

theorem maximum_pos (P : Plane) (i : ℕ) : 0 < maximum P i :=
  (P.q_pos i).trans_le (le_maximum P le_rfl)

def fraction (P : Plane) (l : ℕ) :=
  maximum P l ^ ((3:ℝ)/2) / (P.q l * P.q (l+1))

def Envelope (P : Plane) := Tendsto (fraction P) atTop (𝓝 0)

theorem split_fraction (P : Plane) (i : ℕ) :
    fraction P i = Real.sqrt (maximum P i) * maximum P i / (P.q i*P.q (i+1)) := by
  rw [fraction,show (3:ℝ)/2 = 1/2+1 by norm_num,Real.rpow_add (maximum_pos P i),
    ← Real.sqrt_eq_rpow,Real.rpow_one]

theorem test_le (P : Plane) (hd : 1 ≤ d) (i : ℕ) : bill P d i ≤ fraction P (i+d) := by
  rw [split_fraction,bill,priceOne]
  have h0 := P.q_pos (i+d)
  have h1 := P.q_pos (i+d+1)
  exact div_le_div_of_nonneg_right (mul_le_mul
    (Real.sqrt_le_sqrt (le_maximum P (by omega))) (le_maximum P (by omega))
    (P.q_pos _).le (Real.sqrt_nonneg _)) (by positivity)

/-- The envelope test itself forces growth, even if the sequence decreases
by arbitrarily large factors. -/
theorem Envelope.grows (h : Envelope P) : Grows P := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hh (i : ℕ) : (P.q (i+1))⁻¹ ≤ fraction P i := by
    rw [split_fraction,le_div_iff₀ (mul_pos (P.q_pos _) (P.q_pos _)),mul_left_comm,
      inv_mul_cancel₀ (P.q_pos _).ne',mul_one]
    have hl := le_maximum P (le_refl i)
    exact hl.trans (le_mul_of_one_le_left (maximum_pos P i).le
      (Real.one_le_sqrt.mpr ((P.q_one _).trans hl)))
  have he : Tendsto (fun i => (P.q (i+1))⁻¹) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun i => (inv_pos.mpr (P.q_pos _)).le) hh,?_⟩
    exact Eventually.of_forall fun i => inv_pos.mpr (P.q_pos _)
  simpa only [Function.comp_def,inv_inv] using tendsto_inv_nhdsGT_zero.comp he

theorem Envelope.tests (h : Envelope P) (hδ : 0 < δ) :
    ∀ᶠ d in atTop, Tests P δ d := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds hδ))
  filter_upwards [eventually_ge_atTop (m+1)] with d hd i
  exact (test_le P (by omega : 1 ≤ d) i).trans (hm _ (by omega)).le

theorem monotone_envelope (h : Monotone P.q) (g : Grows P) : Envelope P := by
  have hl := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp g)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
  · intro i
    rw [split_fraction]
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (maximum_pos P _).le)
      (mul_pos (P.q_pos _) (P.q_pos _)).le
  intro i
  have hm : maximum P i = P.q i := by
    exact le_antisymm (Finset.sup'_le _ _ fun k hk =>
      h (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) (le_maximum P le_rfl)
  change fraction P i ≤ (Real.sqrt (P.q i))⁻¹
  rw [split_fraction,hm,div_le_iff₀ (mul_pos (P.q_pos _) (P.q_pos _)),
    ← div_eq_inv_mul,le_div_iff₀ (Real.sqrt_pos.mpr (P.q_pos i))]
  calc
    _ = P.q i * P.q i := by
      rw [mul_right_comm,Real.mul_self_sqrt (P.q_pos _).le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h (Nat.le_succ i)) (P.q_pos _).le

end LeanLibrary.SatelliteShrinking
