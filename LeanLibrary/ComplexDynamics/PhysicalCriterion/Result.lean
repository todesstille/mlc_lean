module

public import LeanLibrary.ComplexDynamics.PhysicalCriterion.Backward

/-! PhysicalCriterion — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalCriterion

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

def initialBound (A : System) (P : Plane) :=
  544*diam (levelLocus P.sectors 0)/A.R

theorem decay (h : Valid A P n) {s : ℕ → ℝ} (e : Estimates P.sectors n s A.R A.E A.t)
    (hi : i ≤ n) : s (i+1) ≤ initialBound A P * (17/25:ℝ)^i := by
  induction i with
  | zero =>
    rw [pow_zero,mul_one,initialBound,le_div_iff₀ A.disk]
    linarith [e.lower 0 (Nat.zero_le _)]
  | succ i ih =>
    have hs := e.positive (i+1) (by omega) (by omega)
    have ht := e.positive (i+1+1) (by omega) (by omega)
    have hq : (5:ℝ) ≤ (P.angle (i+1)).den := A.high.trans (h.2 _ hi).le
    have hh := (div_le_iff₀ hs).mp (e.ratio (i+1) (by omega) hi).2.1
    have h1 : s (i+1+1) ≤ s (i+1)*(17/25) := by
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hq 2) ht.le
      linarith
    rw [pow_succ,← mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num))

theorem geometric (h : Valid A P n) (g : Singles P n A.C)
    (hd : 1 ≤ d) (hn : b+(d+1) ≤ n) (hs : Seed A P b (d+1) n)
    (test : ∀ i < b, bill P (d+1) i ≤ A.δ) :
    diam (levelLocus P.sectors n) ≤ 136*(initialBound A P*(17/25:ℝ)^d)*A.B := by
  obtain ⟨s,e⟩ := A.estimates h.1 h.2
  have hh := (finite h g e (by omega) hn hs test).2.2
  have hp := e.positive (d+1) (by omega) (by omega)
  have he := decay h e (show d ≤ n by omega)
  have hb : 0 < A.B := by linarith [A.base]
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num))
    (div_le_self hb.le (P.q_one _)) (div_nonneg hb.le (P.q_pos _).le)
    (mul_nonneg (by norm_num) (hp.le.trans he)))

theorem shrink_small (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    (hs : ∀ ε > (0:ℝ), ∃ n, diam (levelLocus S n) < ε) : Shrinks S := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := hs ε hε
  filter_upwards [eventually_ge_atTop n] with k hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg diam_nonneg]
  exact (diam_mono (level_nesting h S hk) (copy_compact S n).isBounded).trans_lt hn

/-- No growth condition or size theorem is needed if suitable starting
marks exist at arbitrarily large depths. The estimates need hold only for
the chosen cutoffs. -/
theorem shrink_seeds (s : ∀ m : ℕ, ∃ d b n, m ≤ d ∧ Valid A P n ∧ Singles P n A.C ∧
    b+d ≤ n ∧ Seed A P b d n ∧ ∀ i < b, bill P d i ≤ A.δ) :
    Shrinks P.sectors := by
  apply shrink_small P.main.2
  intro ε hε
  have hl : Tendsto (fun d : ℕ => 136*(initialBound A P*(17/25:ℝ)^d)*A.B) atTop (𝓝 0) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 17/25) (by norm_num)
    simpa using ((hh.const_mul (initialBound A P)).const_mul 136).mul_const A.B
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds hε))
  obtain ⟨_|d,b,n,hd,h,g,hn,hs,ht⟩ := s (m+2)
  · omega
  exact ⟨n,(geometric h g (by omega) hn hs ht).trans_lt (hm d (by omega))⟩

end LeanLibrary.PhysicalCriterion
