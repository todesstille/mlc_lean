module

public import LeanLibrary.ComplexDynamics.ExteriorPiece.Result

/-! Uniform interior rectangles for all physical boundary pieces. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SideRectangles

open Complex Function Set Filter Metric Topology
open LeanLibrary.CanonicalRays LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorPolygon LeanLibrary.SquaringPolygon LeanLibrary.ExteriorSheets
open LeanLibrary.PeriodExtension LeanLibrary.LiftDifferentials LeanLibrary.KoenigsGerms
open LeanLibrary.StabilizedBranches LeanLibrary.SheetGerms LeanLibrary.RegularPullbacks
open LeanLibrary.StraightenedOrbits LeanLibrary.SatellitePlanes
variable {x y z c e M L a b : ℂ} {f g G u v U V B R : ℂ → ℂ}
variable {Φ A : ℂ ≃ₜ ℂ} {N p j n m : ℕ} {W : Set ℂ}

open LeanLibrary.PhysicalInversion

open LeanLibrary.SchlichtDiskBounds LeanLibrary.LayerDistortion LeanLibrary.PeriodTiles
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.SheetRayFormula
variable {θ ω t s d l r : ℝ} {D : ℂ → ℂ}

open LeanLibrary.ExteriorPiece

open LeanLibrary.ExteriorPiece
variable {a₁ a₂ η : ℝ} {K : Set ℂ}

/-- t is the height, s the normalized angle. -/
def loc (t s : ℝ) : ℂ := t + s*I
@[simp] theorem loc_re (t s : ℝ) : (loc t s).re = t := by simp [loc]
@[simp] theorem loc_im (t s : ℝ) : (loc t s).im = s := by simp [loc]

def rect (x : ℂ) (d l : ℝ) : Set ℂ :=
  {z | x.re-d < z.re ∧ z.re < x.re+d ∧ x.im-l < z.im ∧ z.im < x.im+l}

theorem closed_rect (hd : 0 < d) (hl : 0 < l) :
    z ∈ closure (rect x d l) ↔
      x.re-d ≤ z.re ∧ z.re ≤ x.re+d ∧ x.im-l ≤ z.im ∧ z.im ≤ x.im+l := by
  let H := Complex.equivRealProdCLM.toHomeomorph
  have he : rect x d l = H ⁻¹' (Ioo (x.re-d) (x.re+d) ×ˢ Ioo (x.im-l) (x.im+l)) := by
    ext w
    change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _ ∧ _
    tauto
  rw [he,← H.preimage_closure,closure_prod_eq,closure_Ioo (by linarith : x.re-d ≠ x.re+d),
    closure_Ioo (by linarith : x.im-l ≠ x.im+l)]
  change ((x.re-d ≤ z.re ∧ z.re ≤ x.re+d) ∧ x.im-l ≤ z.im ∧ z.im ≤ x.im+l) ↔ _
  tauto

theorem convex_rect (x : ℂ) (d l : ℝ) : Convex ℝ (rect x d l) := by
  intro u hu v hv a b ha hb he
  have h₁ := (convex_Ioo (x.re-d) (x.re+d)) (show u.re ∈ Ioo _ _ from ⟨hu.1,hu.2.1⟩)
    (show v.re ∈ Ioo _ _ from ⟨hv.1,hv.2.1⟩) ha hb he
  have h₂ := (convex_Ioo (x.im-l) (x.im+l)) hu.2.2 hv.2.2 ha hb he
  simp only [rect,mem_ofPred_eq,add_re,add_im,smul_re,smul_im]
  exact ⟨h₁.1,h₁.2,h₂⟩

theorem near (hd : 0 < d) (hl : 0 < l) (he : d+l = 5*t/8) (hw : z ∈ closure (rect x d l)) :
    z ∈ closedBall x (5*t/8) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (closed_rect hd hl).mp hw
  rw [mem_closedBall,dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [sub_re,sub_im,← he]
  exact add_le_add (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem piece (ht : 0 < t) (hd : t/8 ≤ d) (hl : t/8 ≤ l)
    (he : d+l = 5*t/8) (hx : 3*t/4 ≤ x.re) (hx' : x.re ≤ 1) :
    Piece x t (rect x d l) := by
  refine ⟨ht,hx,hx',(convex_rect ..).isPreconnected,?_,?_⟩
  · intro z hz
    exact mem_ball.mpr ((mem_closedBall.mp (near (by linarith : 0 < d) (by linarith : 0 < l)
      he (subset_closure hz))).trans_lt (by linarith))
  intro z hz
  rw [mem_ball,dist_eq_norm] at hz
  have hh := abs_lt.mp ((abs_re_le_norm (z-x)).trans_lt hz)
  have hi := abs_lt.mp ((abs_im_le_norm (z-x)).trans_lt hz)
  rw [sub_re] at hh
  rw [sub_im] at hi
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end LeanLibrary.SideRectangles
