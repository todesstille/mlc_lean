module

public import LeanLibrary.ComplexDynamics.TransferLoss.Systems

/-! TransferLoss — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransferLoss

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

open LeanLibrary.SatelliteShrinking

variable {q D : ℕ → ℝ} {a : ℕ → ℕ} {u : ℕ → ℕ → ℝ} {m N : ℕ}

def Localized (P : Plane) (A : System) (n m N : ℕ) (D : ℕ → ℝ) :=
  ∃ s, Estimates P.sectors n s A.R A.E A.t ∧
    ∃ j, 3 ≤ j ∧ N-m ≤ j ∧ j ≤ N ∧
      (∑ l ∈ Finset.Ico (j+1) (N+1), P.q l) ≤ 2*A.B*∑ l ∈ Finset.range m, D l ∧
      P.rad 0 j n ≤ 2*A.B/P.q j ∧
      P.X 0 n ⊆ closedBall (P.root (j-1)) (68*s j*(2*A.B/P.q j)) ∧
      diam (P.X 0 n) ≤ 136*s j*(2*A.B/P.q j) ∧
      s (n+1)*A.R/544 ≤ diam (P.X 0 n)

theorem localization (h : Valid A P n) (hp : Partition a m N) (hn : N ≤ n)
    (r : Rules P.q D A.B a m N (U P n)) :
    Localized P A n m N D := by
  obtain ⟨s,e⟩ := A.estimates h.1 h.2
  obtain ⟨j,hj,h0,h1,hu,hc⟩ :=
    count (by linarith [A.base]) (fun i => (P.q_pos i).le) hp r
  have hr := (u_bound P _ (h1.trans hn) (by linarith [A.base] : 0 < 2*A.B)).mp hu
  refine ⟨s,e,j,hj,h0,h1,hc,hr,?_⟩
  cases j with
  | zero => omega
  | succ j =>
    have hh := h.localize e (h1.trans hn) hr
    exact ⟨hh.1,hh.2,e.lower n le_rfl⟩

theorem partition_bound (s : AtDepth A 3) (h : Valid A P n)
    (hp : Partition a m N) (he : a m + 3 = N) (hn : N ≤ n)
    (g : Pairs P A n a m N D) :
    Localized P A n m N (fun l => (margin A.C A.t)⁻¹ * D l) := by
  have hs := s h (show a m+3 ≤ n by omega)
  rw [he] at hs
  have hb := hs.trans (div_le_div_of_nonneg_right A.base (P.q_pos _).le)
  exact localization h hp hn (rules_of_pairs h hp hn hb g)

theorem weight_ge (P : Plane) (hi : i ≤ b) : 1 ≤ weight P i b := by
  refine one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr ?_) (P.q_one _)
  have he : chainPeriod P.angle i ≤ chainPeriod P.angle b := by
    induction hi with
    | refl => exact le_rfl
    | @step b _ ih =>
      rw [P.main.2.periods]
      exact ih.trans (Nat.le_mul_of_pos_right _ (P.angle b).den_pos)
  exact (one_le_div (by exact_mod_cast chain_positive P.angle i)).mpr (by exact_mod_cast he)

/-- In particular, with the comparison of Proposition 2.2, the
arithmetic test on the two denominators suffices. N=n-1 in the paper
with our zero-based angle convention. -/
theorem partition_uniform (hs : Start 3) (g : Across Q C) (Q' B : ℝ) :
    ∃ A : System, Q' ≤ A.Q ∧ B ≤ A.B ∧
      ∀ {P : Plane} {n N m a}, Valid A P n →
        Partition a m N → a m + 3 = N → N < n →
        (∀ l < m, ∀ j, a (l+1)+3 ≤ j → j ≤ N →
          weight P (a l) (a (l+1)) / (P.q (j-1)*P.q j) ≤ A.δ) →
        Localized P A n m N (fun l => (margin A.C A.t)⁻¹ * weight P (a l) (a (l+1))) := by
  obtain ⟨A,hq,hc,hb,s⟩ := at_depth hs (max Q Q') C B
  refine ⟨A,(le_max_right ..).trans hq,hb,?_⟩
  intro P n N m a h hp he hn ht
  apply partition_bound (D := fun l => weight P (a l) (a (l+1))) s h hp he hn.le
  intro l hl
  have hh := hp.step l hl
  have hg := @g P n h.1 (fun j hj => ((le_max_left ..).trans hq).trans_lt (h.2 j hj))
  refine ⟨weight_ge P hh.le,?_⟩
  intro j hj hj'
  exact ⟨(hg hh (by omega) (lt_of_le_of_lt hj' hn)).matching hh (by omega) hc,
    (hg (j := j-1) hh (by omega) (by omega)).matching hh (by omega) hc,
    ht l hl j hj hj'⟩

end LeanLibrary.TransferLoss
