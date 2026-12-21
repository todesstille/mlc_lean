module

public import LeanLibrary.ComplexDynamics.SheetRayFormula.Clock

/-! SheetRayFormula — Tail. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetRayFormula

open Complex Function Set Filter Metric Topology
open scoped ComplexConjugate
open LeanLibrary.DynamicalRays LeanLibrary.ExternalSeries LeanLibrary.ExternalApproximants
open LeanLibrary.CanonicalRays LeanLibrary.CanonicalFixedMarks
open LeanLibrary.QuadrantMotion LeanLibrary.QuadrantDisks
open LeanLibrary.BackwardProgress LeanLibrary.ZeroRayTurns LeanLibrary.FirstPhaseGeometry
open LeanLibrary.SignedPhaseGeometry LeanLibrary.OrientedRayDisk LeanLibrary.FirstPhaseDisks
variable {α : ℚ} {a c w u z β : ℂ} {P Q L X σ : ℝ} {G : ℂ → ℂ}

open LeanLibrary.OppositeLanding

open LeanLibrary.RegularPullbacks LeanLibrary.StabilizedBranches LeanLibrary.ExteriorSheets
open LeanLibrary.SheetEnds LeanLibrary.KoenigsGerms LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorPolygon
variable {p : ℕ} {M b : ℂ} {κ V B : ℂ → ℂ} {i : Family c p M V (seriesAt c)}

open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.SquaringPolygon
variable {s t : ℝ}

def waitTime := max 1 (time (1/5) speed (deep+1)+1)
def minimum := 10*(deep+1)
def rate (α : ℚ) (z : ℂ) := -(beta α z).im

theorem wait_pos : 0 < waitTime := zero_lt_one.trans_le (le_max_left ..)

theorem enough (h : Geometry (beta α z) (face α c) P Q) (hp : minimum ≤ P) :
    (deep+1)*rate α z ≤ 1/2 := by
  have hh : minimum*rate α z ≤ 5 :=
    (mul_le_mul_of_nonneg_right hp h.actual.win.shape.pos.le).trans h.size.upper
  unfold minimum at hh;linarith

theorem depth_lt (h : Geometry (beta α z) (face α c) P Q) (hp : minimum ≤ P) :
    deep*(-(beta α z).im) < 1 := by
  have hh := enough h hp
  unfold rate at hh
  linarith [h.actual.win.shape.pos]

theorem late_value (h : Geometry (beta α z) (face α c) P Q) (hc : c ∈ mandelbrotSet)
    (hp : minimum ≤ P) (hx : waitTime ≤ X*rate α z) :
    value c X ∈ OrientedRayDisk.inside α z (deep+1) := by
  have hs : 0 < rate α z := h.actual.win.shape.pos
  have hx' := pos_of_mul_pos_left (wait_pos.trans_le hx) hs.le
  rw [synchronized]
  exact late_inside h hc (add_pos hx' offset_pos).le (enough h hp)
    ((le_max_right ..).trans (hx.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right offset_pos.le) hs.le)))

theorem tail (h : Geometry (beta α z) (face α c) P Q) (hc : c ∈ mandelbrotSet)
    (hp : minimum ≤ P) (hx : waitTime ≤ X*rate α z) :
    ∀ y : ℝ, 0 < y → y ≤ level X → -point (seriesAt c) y ∈ pocket α z := by
  intro y hy hy'
  have he := late_value h hc hp (hx.trans (mul_le_mul_of_nonneg_right
    (clock_le hy hy') h.actual.win.shape.pos.le))
  rw [value,level_clock hy] at he
  rw [pocket,mem_ofPred_eq,neg_neg]
  exact ⟨he.1,lt_trans (by linarith [h.actual.win.shape.pos] :
    deep*(-(beta α z).im) < (deep+1)*(-(beta α z).im)) he.2⟩

theorem coordinates (h : Geometry (beta α z) (face α c) P Q) (hc : c ∈ mandelbrotSet)
    (hp : minimum ≤ P) (hx : waitTime ≤ X*rate α z) :
    ‖disk (1-z) (value c X)‖ < 1-(deep+1)*rate α z ∧
    undo (1-z) (disk (1-z) (value c X)) = value c X := by
  have he := late_value h hc hp hx
  have hd := he.2
  rw [depth,beta,reflected,norm_face] at hd
  refine ⟨by unfold rate beta;linarith,left_inverse (no_equal h) ?_⟩
  intro hh
  have hi : (face α (value c X)).im < 0 := he.1
  rw [hh,show face α (conj (1-z)) = conj (beta α z) by unfold beta face;split <;> rfl,
    conj_im] at hi
  exact h.actual.win.shape.pos.not_ge hi.le

end LeanLibrary.SheetRayFormula
