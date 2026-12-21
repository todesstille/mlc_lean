module

public import LeanLibrary.ComplexDynamics.SideRectangles.Vertical

/-! SideRectangles — Result. -/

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

variable {b₀ : Bool}

def shoulder (η : ℝ) (b : Bool) := loc (9*η/8) (edge b (η/2))
def shelf (η : ℝ) (b : Bool) := rect (shoulder η b) (η/8) (η/2)
def summit := loc (7/8) (1/2)
def roof := rect summit (1/8) (1/2)

theorem shelf_piece (he : 0 < η) (he' : η ≤ 1/4) :
    Piece (shoulder η b₀) η (shelf η b₀) :=
  piece he le_rfl (by linarith) (by ring) (by rw [shoulder,loc_re];linarith)
    (by rw [shoulder,loc_re];linarith)

theorem shelf_strip (he' : η ≤ 1/4) : shelf η b₀ ⊆ strip η := by
  intro w hw
  cases b₀ <;> simp [shelf,shoulder,edge,rect] at hw <;>
    exact ⟨by linarith,by linarith,by linarith,by linarith,Or.inl (by linarith)⟩

theorem on_shoulder (he : 0 < η) (hs : s ∈ Icc 0 η) :
    loc η (edge b₀ s) ∈ closure (shelf η b₀) := by
  apply (closed_rect (by linarith : 0 < η/8) (by linarith : 0 < η/2)).mpr
  cases b₀ <;> simp only [shoulder,loc_re,loc_im,edge,Bool.false_eq_true,ite_true,ite_false] <;>
    exact ⟨by linarith,by linarith,by linarith [hs.1,hs.2],by linarith [hs.1,hs.2]⟩

theorem roof_piece : Piece summit 1 roof :=
  piece one_pos le_rfl (by norm_num) (by norm_num) (by norm_num [summit]) (by norm_num [summit])

theorem roof_strip (he' : η ≤ 1/4) : roof ⊆ strip η := by
  intro w hw
  simp [roof,summit,rect] at hw
  exact ⟨by linarith,by linarith,by linarith,by linarith,Or.inl (by linarith)⟩

theorem on_top (hs : s ∈ Icc (0:ℝ) 1) : loc 1 s ∈ closure roof := by
  apply (closed_rect (by norm_num : (0:ℝ) < 1/8) (by norm_num : (0:ℝ) < 1/2)).mpr
  simp only [summit,loc_re,loc_im]
  exact ⟨by norm_num,by norm_num,by linarith [hs.1],by linarith [hs.2]⟩

end LeanLibrary.SideRectangles
