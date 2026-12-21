module

public import LeanLibrary.ComplexDynamics.PhysicalInversion.Result

/-! Uniform disks in the normalized exterior coordinates near a physical boundary piece. -/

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

/-- s is measured along the sector from the first bounding ray and t
is the external field height divided by 2πω. -/
def normalize (θ ω : ℝ) (z : ℂ) := (ω:ℂ)*z + θ*I
def external (c : ℂ) (θ ω : ℝ) := point (seriesAt c) ∘ normalize θ ω
def upper := {z : ℂ | 0 < z.re}

theorem re (θ ω : ℝ) (z : ℂ) : (normalize θ ω z).re = ω*z.re := by simp [normalize]

theorem distance (θ : ℝ) (hw : 0 < ω) (x z : ℂ) :
    dist (normalize θ ω z) (normalize θ ω x) = ω*dist z x := by
  rw [dist_eq_norm,dist_eq_norm,normalize,normalize,add_sub_add_right_eq_sub,
    ← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw]

theorem injective (θ : ℝ) (hw : 0 < ω) : Injective (normalize θ ω) := by
  intro x y he
  have hh := distance θ hw y x
  rw [he,dist_self] at hh
  exact dist_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hw.ne')

theorem in_upper (hx : r ≤ x.re) : ball x r ⊆ upper := by
  intro z hz
  have hh := (abs_re_le_norm (z-x)).trans_lt (show ‖z-x‖ < r by rwa [← dist_eq_norm])
  rw [sub_re,abs_lt] at hh
  change 0 < z.re
  linarith

theorem escape (hc : c ∈ mandelbrotSet) (θ : ℝ) (hw : 0 < ω) (hz : z ∈ upper) :
    external c θ ω z ∉ filled c := by
  apply outside_iff.mp
  apply ExteriorPolygon.exterior (chosen_chart hc)
  rw [re];exact mul_pos hw hz

theorem zone (hc : c ∈ mandelbrotSet) (θ : ℝ) (hw : 0 < ω)
    (hr : 0 < r) (hx : r ≤ x.re) (hh : ω*x.re ≤ 1/2) :
    Target c (ball x r) (external c θ ω) := by
  have hp := mul_pos hw (hr.trans_le hx)
  have he := ExteriorWedges.point_disk (z := normalize θ ω x) (chosen_chart hc)
    (by rwa [re]) (by rwa [re])
  have hs : MapsTo (normalize θ ω) (ball x r) (ball (normalize θ ω x) (normalize θ ω x).re) := by
    intro w h
    rw [mem_ball,distance θ hw,re]
    exact mul_lt_mul_of_pos_left ((mem_ball.mp h).trans_le hx) hw
  refine ⟨isOpen_ball,(convex_ball x r).isSimplyConnected ⟨x,mem_ball_self hr⟩,
    fun z hz => (he.analytic _ (hs hz)).comp
      ((analyticAt_const.mul analyticAt_id).add analyticAt_const),
    he.injective.comp (injective θ hw).injOn hs,?_⟩
  intro z hz n hh
  exact escape hc θ hw (in_upper hx hz) (hh.symm ▸ (filled_iter_iff c c n).mpr (critical_value hc))

end LeanLibrary.ExteriorPiece
