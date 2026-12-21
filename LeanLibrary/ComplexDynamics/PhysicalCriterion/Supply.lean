module

public import LeanLibrary.ComplexDynamics.PhysicalTransfer.Result

/-! Part I, §2.4. The finite criterion on actual satellite copies. -/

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

def weight (P : Plane) (i b : ℕ) : ℝ :=
  Real.sqrt ((chainPeriod P.angle b:ℝ) / (chainPeriod P.angle i:ℝ)) * P.q b

def priceOne (P : Plane) (i : ℕ) := Real.sqrt (P.q i)*P.q (i+1)

theorem weight_one (P : Plane) (i : ℕ) :
    weight P i (i+1) = priceOne P i := by
  have hp : (chainPeriod P.angle i:ℝ) ≠ 0 := by
    exact_mod_cast (chain_positive P.angle i).ne'
  unfold weight priceOne
  rw [P.main.2.periods,Nat.cast_mul,mul_div_cancel_left₀ _ hp]
  rfl

theorem price_one (P : Plane) (i : ℕ) : 1 ≤ priceOne P i :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (P.q_one _)) (P.q_one _)

/-- Proposition 2.2, over all admissible marked planes. n is the
zero-based index of the last digit, so j < n is the repelling range. -/
def Across (Q C : ℝ) :=
  ∀ {P : Plane} {n}, Signed P.angle n → High Q P.angle n →
    ∀ {i b j}, i < b → b < j → j < n → Cost P i b j n C (weight P i b)

/-- One word may only have estimates along a relation, and one-level
prices alone suffice for the finite criterion. -/
def Singles (P : Plane) (n : ℕ) (C : ℝ) :=
  ∀ {i j}, i+1 < j → j < n → Match P i (i+1) j n C (priceOne P i)

def Supply (A : System) := ∀ {P : Plane} {n}, Valid A P n → Singles P n A.C

theorem Across.supply (g : Across Q C) (hq : Q ≤ A.Q) (hc : C ≤ A.C) : Supply A := by
  intro P n h i j hi hj
  rw [← weight_one]
  exact (g h.1 (fun k hk => hq.trans_lt (h.2 k hk)) (Nat.lt_succ_self i) hi hj).matching
    (Nat.lt_succ_self i) (by omega) hc

theorem Across.system (g : Across Q C) (Q' B : ℝ) :
    ∃ A : System, Q' ≤ A.Q ∧ B ≤ A.B ∧ Supply A := by
  obtain ⟨A,hq,hc,hb⟩ := systems (max Q Q') C B
  exact ⟨A,(le_max_right ..).trans hq,hb,g.supply ((le_max_left ..).trans hq) hc⟩

end LeanLibrary.PhysicalCriterion
