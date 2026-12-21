module

public import LeanLibrary.ComplexDynamics.SheetTurns.Late

/-! SheetTurns — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetTurns

open Complex Function Set Filter Metric Topology
open scoped ComplexConjugate
open LeanLibrary.CanonicalRays LeanLibrary.DynamicalRays LeanLibrary.ExternalSeries LeanLibrary.ExternalApproximants
open LeanLibrary.SignedPhaseGeometry LeanLibrary.OrientedRayDisk LeanLibrary.FirstPhaseGeometry
open LeanLibrary.BackwardTurns LeanLibrary.ZeroRayTurns LeanLibrary.ContinuousZeroTurns
open LeanLibrary.SheetRayFormula LeanLibrary.ExteriorSheets LeanLibrary.OppositeLanding
open LeanLibrary.QuadrantMotion LeanLibrary.BackwardProgress LeanLibrary.SchlichtTurn
variable {α : ℚ} {z c : ℂ} {P Q X Y d : ℝ} {M : ℂ} {V B : ℂ → ℂ}
variable {p n : ℕ} {i : Family c p M V (seriesAt c)}

def lengthFactor := beginning+duration

theorem length_pos : 0 < lengthFactor := add_pos beginning_pos duration_pos

theorem period_pos (h : Geometry (beta α z) (face α c) P Q) : 0 < P :=
  pos_of_mul_pos_left (zero_lt_one.trans_le h.size.lower) h.actual.win.shape.pos.le

/-- Uniform in the sheet, the return period and the choice of lift.
P here is just the first denominator of the straightened word. -/
theorem window (h : Geometry (beta α z) (face α c) P Q)
    (hc : c ∈ mandelbrotSet) (hp : threshold ≤ P) (hb : Formula α z i B)
    (hx : 0 ≤ X)
    (ho : ∀ s ∈ Icc X (X+lengthFactor*P), dist (branch i (axisPt s)) (branch i (axisPt X)) ≤ d) :
    dist (B 0) (branch i (axisPt X)) ≤ 33*d := by
  let Y := max X (beginning*P)
  have hy : X ≤ Y := le_max_left ..
  have he : Y ≤ X+beginning*P := max_le (le_add_of_nonneg_right
    (mul_pos beginning_pos (period_pos h)).le) (le_add_of_nonneg_left hx)
  have hs : beginning ≤ Y*rate α z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) h.actual.win.shape.pos.le)
    rw [mul_assoc]
    exact le_mul_of_one_le_right beginning_pos.le h.size.lower
  have ht : Y+duration*P ≤ X+lengthFactor*P := by unfold lengthFactor;linarith
  have hw := ho Y ⟨hy,(le_add_of_nonneg_right (mul_pos duration_pos (period_pos h)).le).trans ht⟩
  have hv : ∀ s ∈ Icc Y (Y+duration*P),
      dist (branch i (axisPt s)) (branch i (axisPt Y)) ≤ d+d := by
    intro s hh
    exact (dist_triangle_right _ _ (branch i (axisPt X))).trans
      (add_le_add (ho s ⟨hy.trans hh.1,hh.2.trans ht⟩) hw)
  exact (dist_triangle _ (branch i (axisPt Y)) _).trans
    (by linarith [late h hc hp hb hs hv])

def length (P : ℝ) : ℕ := ⌈lengthFactor*P⌉₊+2

theorem length_le (hp : 1 ≤ P) : (length P : ℝ) ≤ (lengthFactor+3)*P := by
  have hl := mul_pos length_pos (zero_lt_one.trans_le hp)
  unfold length
  push_cast
  linarith [Nat.ceil_lt_add_one hl.le]

theorem length_lower (P : ℝ) : lengthFactor*P+2 ≤ length P := by
  unfold length
  push_cast
  linarith [Nat.le_ceil (lengthFactor*P)]

end LeanLibrary.SheetTurns
