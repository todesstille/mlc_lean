module

public import LeanLibrary.ComplexDynamics.SideRectangles.Shape

/-! SideRectangles — Vertical. -/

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

/-- The physical cell in the escaping part of the normalized strip.
At the shoulder height itself only the middle interval belongs. -/
def strip (η : ℝ) := {w : ℂ | 0 < w.re ∧ w.re < 1 ∧ 0 < w.im ∧ w.im < 1 ∧
  (η < w.re ∨ (η < w.im ∧ w.im < 1-η))}

def edge (b : Bool) (x : ℝ) := if b then 1-x else x
def base (η t : ℝ) := if η ≤ t then (0:ℝ) else η
def pole (η : ℝ) (b : Bool) (t : ℝ) :=
  loc (3*t/2) (edge b (base η t + t/8))
def vertical (η : ℝ) (b : Bool) (t : ℝ) :=
  rect (pole η b t) (t/2) (t/8)

variable {b₀ : Bool}

theorem vertical_piece (ht : 0 < t) (ht' : t ≤ 1/2) :
    Piece (pole η b₀ t) t (vertical η b₀ t) :=
  piece ht (by linarith) le_rfl (by ring) (by rw [pole,loc_re];linarith)
    (by rw [pole,loc_re];linarith)

theorem limit_point (ht : 0 < t) (hs : s ∈ Icc t (2*t)) :
    loc s (edge b₀ (base η t)) ∈ closure (vertical η b₀ t) := by
  apply (closed_rect (by linarith : 0 < t/2) (by linarith : 0 < t/8)).mpr
  obtain ⟨hl,hu⟩ := hs
  cases b₀ <;> simp only [pole,loc_re,loc_im,edge,Bool.false_eq_true,ite_true,ite_false] <;>
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem vertical_height (hw : z ∈ vertical η b₀ t) : t < z.re ∧ z.re < 2*t := by
  simp only [vertical,rect,pole,loc_re,loc_im,mem_ofPred_eq] at hw
  constructor <;> linarith [hw.1,hw.2.1]

theorem vertical_strip (he : 0 < η) (he' : η ≤ 1/4) (ht' : t ≤ 1/2) :
    vertical η b₀ t ⊆ strip η := by
  intro w hw
  obtain ⟨hl,hu⟩ := vertical_height hw
  have hh : base η t < w.im ∧ w.im < 1-base η t := by
    have hh : base η t ≤ 1/4 := by unfold base;split <;>linarith
    cases b₀ <;> simp [vertical,rect,pole,edge] at hw <;>
      exact ⟨by linarith [hw.2.2.1,hw.2.2.2],by linarith [hw.2.2.1,hw.2.2.2]⟩
  have hp : 0 ≤ base η t := by unfold base;split <;>linarith
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_⟩
  by_cases hh' : η ≤ t
  · exact Or.inl (hh'.trans_lt hl)
  · rw [base,ite_eq_right hh'] at hh
    exact Or.inr hh

end LeanLibrary.SideRectangles
