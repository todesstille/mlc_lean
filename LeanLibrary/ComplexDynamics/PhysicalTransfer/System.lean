module

public import LeanLibrary.ComplexDynamics.SatellitePlanes.Result

/-! Part I, §§2 and 8. Transfer on arbitrary blocks in the actual marked planes. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalTransfer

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

/-- A common choice for all planes, cutoffs, weights and transfer depths. -/
structure System where
  Q : ℝ
  R : ℝ
  E : ℝ
  t : ℝ
  C : ℝ
  B : ℝ
  high : 5 ≤ Q
  disk : 0 < R
  eight : 8 ≤ E
  small : 0 < t
  cap : t ≤ 1
  bound : E ≤ C
  scale : amplitude C ≤ B
  threshold : 2*B/t ≤ Q
  estimates : ∀ {P : Plane} {n}, Signed P.angle n → High Q P.angle n →
    ∃ s, Estimates P.sectors n s R E t

theorem systems (Q C B : ℝ) :
    ∃ A : System, Q ≤ A.Q ∧ C ≤ A.C ∧ B ≤ A.B := by
  obtain ⟨q,r,e,u,_,hr,he,hu,hu',h⟩ := ReadingPhysicalMarks.uniform
  let c := max C e
  let b := max B (amplitude c)
  let a := max (max Q q) (max 5 (2*b/u))
  have hl : max Q q ≤ a := le_max_left ..
  have hh : max 5 (2*b/u) ≤ a := le_max_right ..
  refine ⟨⟨a,r,e,u,c,b,(le_max_left ..).trans hh,hr,he,hu,hu',le_max_right ..,
    le_max_right ..,(le_max_right ..).trans hh,?_⟩,(le_max_left ..).trans hl,
    le_max_left ..,le_max_left ..⟩
  intro P n hs hq
  exact h P.main hs (fun j hj => ((le_max_right ..).trans hl).trans_lt (hq j hj)) P.sectors

variable (A : System)

theorem System.one : 1 ≤ A.C := by linarith [A.eight,A.bound]
theorem System.base : 8 ≤ A.B := by
  have hh := A.scale
  unfold amplitude at hh
  linarith [A.one]

def System.δ := margin A.C A.t / (2*A.B)

theorem System.δ_pos : 0 < A.δ :=
  div_pos (margin_control A.one A.small A.cap).1 (by linarith [A.base])

def Valid (A : System) (P : Plane) (n : ℕ) := Signed P.angle n ∧ High A.Q P.angle n

variable {A : System}

theorem Valid.tail (h : Valid A P n) (hi : i ≤ n) : Valid A (P.drop i) (n-i) :=
  P.word h.1 h.2 hi

theorem Valid.small (h : Valid A P n) (hj : j ≤ n) : 2*A.B/P.q j ≤ A.t := by
  rw [div_le_iff₀ (P.q_pos _),mul_comm A.t]
  exact (div_le_iff₀ A.small).mp (A.threshold.trans (h.2 j hj).le)

theorem Valid.amp (h : Valid A P n) (hj : j ≤ n) : amplitude A.C/P.q j ≤ A.t :=
  (div_le_div_of_nonneg_right (by linarith [A.scale,A.base]) (P.q_pos j).le).trans (h.small hj)

theorem Valid.read (h : Valid A P n) (hi : i < j) (hj : j ≤ n) :
    Reading (P.X i n) (P.mark i j) A.C A.t (P.rad i j n) := by
  have hg := h.tail (show i ≤ n by omega)
  obtain ⟨s,e⟩ := A.estimates hg.1 hg.2
  have g := e.reading (j-i) (n-i) (by omega) (by omega) le_rfl
  exact ⟨g.maximum,fun hr x hx => (g.bend hr x hx).trans
    (mul_le_mul_of_nonneg_right A.bound (sq_nonneg _))⟩

end LeanLibrary.PhysicalTransfer
