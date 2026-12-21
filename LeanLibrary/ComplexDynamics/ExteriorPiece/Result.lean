module

public import LeanLibrary.ComplexDynamics.ExteriorPiece.Bounds

/-! ExteriorPiece — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorPiece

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

open LeanLibrary.PhysicalInversion
variable {K : Set ℂ}

theorem variationBound_pos (ht : 0 < t) (h : Disk B x (3*t/4)) : 0 < variationBound B x t := by
  have := h.center
  unfold variationBound multiplierCost
  positivity

theorem variationBound_square (ht : 0 < t) (h : Disk B x (3*t/4)) :
    variationBound B x t ^ 2 ≤ 1024*multiplierCost^2*area (interiorDisk B x t) := by
  have hh := patch_lower (small_disk ht h (mem_closedBall_self (by linarith)))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 64*multiplierCost^2)).trans_eq (by unfold interiorDisk;ring))
  unfold variationBound
  exact le_of_eq (by ring)

theorem covered_by (h : Piece x t K) (hb : Disk B x (3*t/4))
    (he : EqOn (R ∘ D) B K) :
    interiorDisk B x t ⊆ R '' (D '' ball x (t/8)) := by
  rw [image_image]
  intro z hz
  obtain ⟨y,hy,rfl⟩ := covered (small_disk h.positive hb
    (mem_closedBall_self (by linarith [h.positive]))) hz
  exact ⟨y,hy,he (h.large hy)⟩

/-- A boundary value of the marking, phrased entirely by approach
from the part of the cell where the exterior coordinates are valid. -/
def Boundary (T : ℂ → ℂ) (K : Set ℂ) (w ζ : ℂ) :=
  w ∈ closure K ∧ ζ ∈ slit ∧ Tendsto T (𝓝[K] w) (𝓝 ζ)

theorem trace (i : Family e p M V G)
    (ht : 0 < t) (hb : Disk B x (3*t/4))
    (he : EqOn (physical Φ A i ∘ D) B K)
    (hz : z ∈ closedBall x (5*t/8)) (hw : Boundary (marking Φ G ∘ D) K z y) :
    A (branch i y) = B z := by
  have hh : (𝓝[K] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw.1
  have hu := ((sheet i).analytic _ hw.2.1).continuousAt.tendsto.comp hw.2.2
  have hg := A.continuous.continuousAt.tendsto.comp hu
  have hv := (hb.analytic _ (mem_ball.mpr
    ((mem_closedBall.mp hz).trans_lt (by linarith)))).continuousAt
  exact tendsto_nhds_unique (hg.congr' ((eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ hk => he hk))
    hv.continuousWithinAt

end LeanLibrary.ExteriorPiece
