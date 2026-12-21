module

public import LeanLibrary.ComplexDynamics.DropMass.Retained

/-! DropMass — Result. -/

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

theorem retain (ha : 0 ≤ α) (hr : α < ρ) (hr' : ρ < 1)
    (hk : 1 ≤ K) (hc : 0 ≤ c) (hd : 0 ≤ D) :
    ∃ Q : ℝ, 4 ≤ Q ∧ ∀ {q f : ℕ → ℝ} {u n d : ℕ},
      (∀ i, 1 ≤ q i) → (∀ i < n, Q ≤ q i) → 1 ≤ d → 0 < n → u ≤ n →
      Budget q f u n d K α c D → Retained q u n (span (4*K) ρ) ρ D := by
  let L := span (4*K) ρ
  obtain ⟨Q,hQ,hp⟩ := predecessors ha hr hk hc
  obtain ⟨Q',hQ'⟩ := eventually_atTop.1 (linear_absorb L hr')
  obtain ⟨Q'',hQ''⟩ := eventually_atTop.1 (log_absorb (8*(D+1)) (by norm_num : (0:ℝ) < 1))
  refine ⟨max Q (max Q' Q''),hQ.trans (le_max_left ..),?_⟩
  intro q f u n d hq hh he hn hu h
  have g := hp (fun i hi => (le_max_left ..).trans (hh i hi)) he h
  have hl : 0 ≤ 4*K := by linarith
  have ht : 0 ≤ L := div_nonneg hl (by linarith)
  refine ⟨prefix_bound hq ht (ha.trans hr.le) hr'.le hu,?_⟩
  refine log_cost hq hn ?_ hd ?_ ?_
  · intro j hj
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hj).1).2
  · have hs := rest_sum hq hl hr' g h.nonneg fun i hi =>
      hQ' (q i) ((le_max_left ..).trans ((le_max_right ..).trans (hh i hi)))
    exact hs.trans ((mul_le_mul_of_nonneg_left h.total (by norm_num : (0:ℝ) ≤ 4)).trans_eq
      (by ring))
  · intro i hi
    have hg := hQ'' (q i) ((le_max_right ..).trans ((le_max_right ..).trans (hh i hi)))
    rwa [Real.rpow_one] at hg

/-- All estimates refer to the same last half-full mark. -/
structure Location (A : System) (P : Plane) (n d J : ℕ) (T κ K ρ : ℝ) : Prop where
  cut : Cut P.q κ (row P n T κ) n d J
  read : P.rad 0 J n ≤ A.t
  rate : P.rad 0 J n ≤ (2/κ)/P.q J
  kept : Retained P.q (J+1) n (span (4*K) ρ) ρ (8*K/κ)
  square : mass P.q n ≤ (2 + 16*span (4*K) ρ)*(mass P.q (J+1))^2

theorem locate (ha : 0 ≤ α) (hr : α < ρ) (hr' : ρ < 1)
    (hk : 1 ≤ K) (hc : 0 ≤ C) (hp : 0 < κ) :
    ∃ Q : ℝ, 4 ≤ Q ∧ ∀ {A : System} {P : Plane} {n d : ℕ} {T : ℝ},
      Settings A P n T κ → AtDepth A d → 1 ≤ d → d < n →
      High Q P.angle n →
      Near P.q (U P n) n d K C α → Far P.q (row P n T κ) n d K →
      ∃ J, Location A P n d J T κ K ρ := by
  have hk' := zero_le_one.trans hk
  obtain ⟨Q,hQ,hg⟩ := retain ha hr hr' hk
    (by positivity : 0 ≤ 2/κ*C) (by positivity : 0 ≤ 8*K/κ)
  refine ⟨Q,hQ,?_⟩
  intro A P n d T h s hd hn hh g f
  obtain ⟨J,hJ,h1,hb⟩ := debit h s hd hn hc hk' g f
  have hm := hg P.q_one (fun i hi => (hh i hi.le).le) hd (by omega) hJ.upper hb
  have hl : 0 ≤ span (4*K) ρ := div_nonneg (by positivity) (by linarith)
  have he : 1 ≤ mass P.q (J+1) := by
    have hh' := mass_lower (q := P.q) (n := J+1) fun i hi =>
      hQ.trans (hh i (hi.le.trans hJ.upper)).le
    exact le_trans (by exact_mod_cast (show 1 ≤ J+1 by omega)) hh'
  exact ⟨J,hJ,h1.1,h1.2,hm,hm.square hJ.upper hl P.q_one he⟩

end LeanLibrary.DropMass
