module

public import LeanLibrary.ComplexDynamics.SchlichtTurn.Result

/-! Uniformly bounded windows of oscillations on the canonical logarithmic sheets. -/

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

def gap := fee ZeroRayTurns.radius 34 FirstPhaseGeometry.speed
def duration := 16/FirstPhaseGeometry.speed+1
def depthLevel := deep + 2*gap
def beginning := max waitTime (time (1/5) FirstPhaseGeometry.speed depthLevel+1)
def threshold := max SheetRayFormula.minimum (10*depthLevel)

theorem speed_pos : 0 < FirstPhaseGeometry.speed := by
  unfold FirstPhaseGeometry.speed ZeroRayTurns.radius
  positivity

theorem gap_pos : 0 < gap := by
  have := speed_pos
  unfold gap fee ZeroRayTurns.radius
  positivity

theorem duration_pos : 0 < duration := by
  have := speed_pos
  unfold duration
  positivity

theorem beginning_pos : 0 < beginning := wait_pos.trans_le (le_max_left ..)

theorem original (h : Geometry (beta α z) (face α c) P Q) (hc : c ∈ mandelbrotSet) (X : ℝ) :
    disk (1-z) (value c X) = face α (imageRay (beta α z)
      (seriesAt (param (beta α z))) (X+offset)) := by
  have he := face_ray hc (norm_one (α := ℂ)) α (scale_pos (X+offset))
  rw [face_one] at he
  rw [h.parameter,imageRay,ray,synchronized,ray,← he,beta,reflected,face_involutive]

theorem turn_data (h : Geometry (beta α z) (face α c) P Q) (hc : c ∈ mandelbrotSet)
    (hx : 0 ≤ X) :
    ∃ (F : ℝ → ℂ) (l : ℕ), Continuous F ∧
      (∀ s, Complex.exp (F s) = disk (1-z) (value c s)) ∧
      Real.pi < |(F (X+l)-F X).im| ∧ l*rate α z ≤ duration ∧
      dist (Complex.exp (F (X+l))) (Complex.exp (F X)) ≤ gap*rate α z := by
  obtain ⟨H,hH⟩ := exists_log h.actual
  obtain ⟨n,ha,_,_,hb,he⟩ := loop h.actual hH (add_nonneg hx offset_pos.le)
  let l := n+1
  let F := fun s => face α (H (s+offset))
  have hl : X+l+offset = X+offset+(n+1:ℕ) := by unfold l;ring
  have hf : Continuous F := (face_continuous α).comp (hH.cont.comp (by fun_prop))
  have hh (s : ℝ) : Complex.exp (F s) = face α
      (imageRay (beta α z) (seriesAt (param (beta α z))) (s+offset)) := by
    rw [← hH.eq]
    unfold F face
    split <;> simp [Complex.exp_conj]
  refine ⟨F,l,hf,fun s => (hh s).trans (original h hc s).symm,?_,hb,?_⟩
  · rw [sub_im]
    unfold F
    rw [hl]
    unfold face
    split
    · exact lt_of_lt_of_le (by linarith [Real.pi_pos] :
        Real.pi < (H (X+offset+(n+1:ℕ))).im-(H (X+offset)).im) (le_abs_self _)
    · rw [conj_im,conj_im]
      apply lt_of_lt_of_le _ (neg_le_abs _)
      linarith [Real.pi_pos]
  · rw [hh,hh,hl,dist_eq_norm,show ∀ x y, face α x-face α y = face α (x-y) by
      intro x y;unfold face;split <;> simp,norm_face]
    exact he

end LeanLibrary.SheetTurns
