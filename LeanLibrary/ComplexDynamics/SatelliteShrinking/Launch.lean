module

public import LeanLibrary.ComplexDynamics.PhysicalCriterion.Result

/-! Part I, §2. Shrinking at unbounded successful depths, the running maximum test and monotone tails. -/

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

def UnitTail (P : Plane) := ∀ n, Signed P.angle n

def Grows (P : Plane) := Tendsto P.q atTop atTop

def Tests (P : Plane) (δ : ℝ) (d : ℕ) := ∀ i, bill P d i ≤ δ

/-- Only the depths with both a start and the denominator test matter. -/
def Compatible (P : Plane) (δ : ℝ) :=
  ∀ m : ℕ, ∃ d, m ≤ d ∧ Start d ∧ Tests P δ d

theorem UnitTail.shift (h : UnitTail P) (b : ℕ) : UnitTail (P.drop b) := by
  intro n i hi
  rw [P.angle_drop]
  exact h (b+n) (b+i) (by omega)

theorem Grows.shift (h : Grows P) (b : ℕ) : Grows (P.drop b) := by
  change Tendsto (fun n => (P.drop b).q n) atTop atTop
  simpa only [P.q_drop,Nat.add_comm b] using
    (tendsto_add_atTop_iff_nat (f := P.q) b).2 h

theorem Tests.shift (h : Tests P δ d) (b : ℕ) : Tests (P.drop b) δ d := by
  intro i
  simpa only [bill,priceOne,P.q_drop, Nat.add_assoc] using h (b+i)

theorem Compatible.shift (h : Compatible P δ) (b : ℕ) : Compatible (P.drop b) δ := by
  intro m
  obtain ⟨d,hd,hs,ht⟩ := h m
  exact ⟨d,hd,hs,ht.shift b⟩

/-- The start threshold may depend arbitrarily on d. Only the denominator
window of length d+1 beginning at b is tested. -/
theorem launch (h : Start d) (A : System) (hs : UnitTail P) (hg : Grows P) :
    ∃ b, ∀ n ≥ b+d, Seed A P b d n := by
  obtain ⟨Q,_,_,hp⟩ := h
  obtain ⟨b,hb⟩ := eventually_atTop.1 (hg.eventually (eventually_gt_atTop Q))
  have hq : High Q (P.drop b).angle d := by
    intro k _
    rw [P.angle_drop]
    exact hb (b+k) (by omega)
  refine ⟨b,?_⟩
  intro n hn
  have hh := (hp (P.drop b).main (hs.shift b d) hq (P.drop b).sectors (n-b) (by omega)).1
  unfold PhysicalCriterion.Seed Plane.rad
  rw [Nat.add_sub_cancel_left]
  rw [P.angle_drop] at hh
  exact hh.le.trans (div_le_div_of_nonneg_right A.base (P.q_pos _).le)

theorem with_threshold (s : Supply A) (hs : UnitTail P) (hg : Grows P)
    (hq : ∀ i, A.Q < P.q i) (h : Compatible P A.δ) : Shrinks P.sectors := by
  apply shrink_seeds (A := A)
  intro m
  obtain ⟨d,hd,hh,ht⟩ := h m
  obtain ⟨b,hb⟩ := launch hh A hs hg
  have v : Valid A P (b+d) := ⟨hs _,fun i _ => hq i⟩
  exact ⟨d,b,b+d,hd,v,s v,le_rfl,hb _ le_rfl,fun i _ => ht i⟩

theorem from_compatible (s : Supply A) (hs : UnitTail P) (hg : Grows P)
    (h : Compatible P A.δ) : Shrinks P.sectors := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (hg.eventually (eventually_gt_atTop A.Q))
  apply (P.shrink_drop b).mpr
  apply with_threshold s (hs.shift b) (hg.shift b) _ (h.shift b)
  intro i
  rw [P.q_drop]
  exact hb _ (by omega)

end LeanLibrary.SatelliteShrinking
