module

public import LeanLibrary.ComplexDynamics.PhysicalCriterion.Supply

/-! PhysicalCriterion — Backward. -/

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

def bill (P : Plane) (d i : ℕ) :=
  priceOne P i / (P.q (i+d) * P.q (i+d+1))

def Seed (A : System) (P : Plane) (b d n : ℕ) :=
  P.rad b (b+d) n ≤ A.B / P.q (b+d)

theorem backward (h : Valid A P n) (g : Singles P n A.C)
    (hd : 2 ≤ d) (hn : b+d ≤ n) (hs : Seed A P b d n)
    (test : ∀ i < b, bill P d i ≤ A.δ) : Seed A P 0 d n := by
  induction b with
  | zero => exact hs
  | succ b ih =>
    apply ih (by omega) _ (fun i hi => test i (by omega))
    have hj : b+1 < b+d := by omega
    have hc : b+d < n := by omega
    apply h.reset (Nat.lt_succ_self b) hj hc (price_one P b) (g hj hc) _ (test b (by omega))
    unfold Seed at hs
    rw [show b+1+d = b+d+1 by omega] at hs
    exact hs.trans (div_le_div_of_nonneg_right (by linarith [A.base]) (P.q_pos _).le)

/-- The finite criterion. Retains the same scales for all b and d, works
already for d = 2 and never assumes a bound on angles past the cutoff. -/
theorem finite (h : Valid A P n) (g : Singles P n A.C)
    {s : ℕ → ℝ} (e : Estimates P.sectors n s A.R A.E A.t)
    (hd : 2 ≤ d) (hn : b+d ≤ n) (hs : Seed A P b d n)
    (test : ∀ i < b, bill P d i ≤ A.δ) :
    P.rad 0 d n ≤ A.B/P.q d ∧
    P.X 0 n ⊆ closedBall (P.root (d-1)) (68*s d*(A.B/P.q d)) ∧
    diam (P.X 0 n) ≤ 136*s d*(A.B/P.q d) := by
  have hr := backward h g hd hn hs test
  unfold Seed at hr
  rw [Nat.zero_add] at hr
  refine ⟨hr,?_⟩
  have ht := hr.trans ((div_le_div_of_nonneg_right
    (show A.B ≤ 2*A.B by linarith [A.base]) (P.q_pos _).le).trans (h.small (by omega)))
  cases d with
  | zero => omega
  | succ d => exact e.upper P.main (by omega : d+1 ≤ n) le_rfl ht hr

theorem finite_uniform (g : Across Q C) (Q' B : ℝ) :
    ∃ A : System, Q' ≤ A.Q ∧ B ≤ A.B ∧
      ∀ {P : Plane} {n}, Valid A P n → ∃ s, Estimates P.sectors n s A.R A.E A.t ∧
        ∀ {b d}, 2 ≤ d → b+d ≤ n → Seed A P b d n →
          (∀ i < b, bill P d i ≤ A.δ) →
          P.rad 0 d n ≤ A.B/P.q d ∧
          P.X 0 n ⊆ closedBall (P.root (d-1)) (68*s d*(A.B/P.q d)) ∧
          diam (P.X 0 n) ≤ 136*s d*(A.B/P.q d) := by
  obtain ⟨A,hq,hb,hs⟩ := g.system Q' B
  refine ⟨A,hq,hb,?_⟩
  intro P n h
  obtain ⟨s,e⟩ := A.estimates h.1 h.2
  exact ⟨s,e,fun {_ _} => finite h (hs h) e⟩

end LeanLibrary.PhysicalCriterion
