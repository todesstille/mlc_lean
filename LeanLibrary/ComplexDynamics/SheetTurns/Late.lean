module

public import LeanLibrary.ComplexDynamics.SheetTurns.Data

/-! SheetTurns — Late. -/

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

theorem late_margin (h : Geometry (beta α z) (face α c) P Q)
    (hc : c ∈ mandelbrotSet) (hp : threshold ≤ P) (hx : beginning ≤ X*rate α z) :
    ‖disk (1-z) (value c X)‖ + 2*(gap*rate α z) < OppositeLanding.size α z := by
  have hr : 0 < rate α z := h.actual.win.shape.pos
  have he : depthLevel * rate α z ≤ 1/2 := by
    have hh := (mul_le_mul_of_nonneg_right ((le_max_right ..).trans hp) hr.le).trans h.size.upper
    change 10*depthLevel * rate α z ≤ 5 at hh
    linarith
  have hv := pos_of_mul_pos_left (beginning_pos.trans_le hx) hr.le
  have hh := late_inside h hc (add_pos hv offset_pos).le he ((le_max_right ..).trans
    (hx.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right offset_pos.le) hr.le)))
  have ht := hh.2
  rw [depth,beta,reflected,norm_face] at ht
  rw [synchronized]
  unfold depthLevel at ht
  unfold OppositeLanding.size rate beta
  linarith

theorem travel_bound (h : Geometry (beta α z) (face α c) P Q)
    {r : ℝ} (hr : 0 ≤ r) (hd : X*rate α z ≤ r) : X ≤ r*P := by
  have hs : 0 < rate α z := h.actual.win.shape.pos
  apply le_of_mul_le_mul_right _ hs
  rw [mul_assoc]
  exact hd.trans (le_mul_of_one_le_right hr h.size.lower)

theorem late (h : Geometry (beta α z) (face α c) P Q)
    (hc : c ∈ mandelbrotSet) (hp : threshold ≤ P) (hb : Formula α z i B)
    (hx : beginning ≤ X*rate α z)
    (ho : ∀ s ∈ Icc X (X+duration*P), dist (branch i (axisPt s)) (branch i (axisPt X)) ≤ d) :
    dist (B 0) (branch i (axisPt X)) ≤ 16*d := by
  have hr : 0 < rate α z := h.actual.win.shape.pos
  have hx' := pos_of_mul_pos_left (beginning_pos.trans_le hx) hr.le
  obtain ⟨F,l,hF,he,ht,hl,hd⟩ := turn_data h hc hx'.le
  have hv : 0 < gap*rate α z := mul_pos gap_pos hr
  have ha (s : ℝ) (hs : X ≤ s) := hx.trans (mul_le_mul_of_nonneg_right hs hr.le)
  have he' (s : ℝ) (hs : X ≤ s) :
      branch i (axisPt s) = B (Complex.exp (F s)) := by
    rw [he,hb.equation s ((le_max_left ..).trans (ha _ hs))]
  have hh (s : ℝ) (hs : X ≤ s) :
      ‖Complex.exp (F s)‖ + 2*(gap*rate α z) < OppositeLanding.size α z := by
    rw [he]
    exact late_margin h hc hp (ha s hs)
  have hg : SchlichtDiskBounds.Disk B 0 (OppositeLanding.size α z) :=
    ⟨by linarith [hh X le_rfl,norm_nonneg (Complex.exp (F X))], hb.analytic, hb.injective⟩
  rw [he' _ le_rfl]
  refine SchlichtTurn.turn hg hF.continuousOn (le_add_of_nonneg_right (Nat.cast_nonneg l))
    (fun s hs => by linarith [hh s hs.1]) (hh _ le_rfl).le (by positivity)
    (by linarith) ht ?_
  intro s hs
  rw [← he' s hs.1,← he' X le_rfl]
  exact ho s ⟨hs.1,hs.2.trans (by linarith [travel_bound h duration_pos.le hl])⟩

end LeanLibrary.SheetTurns
