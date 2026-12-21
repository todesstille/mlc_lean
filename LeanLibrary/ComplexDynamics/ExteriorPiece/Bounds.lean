module

public import LeanLibrary.ComplexDynamics.ExteriorPiece.Zone

/-! ExteriorPiece — Bounds. -/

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

/-- Local geometry at scale t. K is the interior portion used to
approach the boundary arc. Its shape need not match the model cell. -/
structure Piece (x : ℂ) (t : ℝ) (K : Set ℂ) : Prop where
  positive : 0 < t
  height : 3*t/4 ≤ x.re
  ceiling : x.re ≤ 1
  connected : IsPreconnected K
  small : K ⊆ ball x (3*t/4)
  large : ball x (t/8) ⊆ K

variable {K : Set ℂ}

theorem Piece.center (h : Piece x t K) : x ∈ K :=
  h.large (mem_ball_self (div_pos h.positive (by norm_num)))

theorem Piece.sheet (h : Piece x t K) (hc : c ∈ mandelbrotSet) (hw : 0 < ω)
    (hw' : ω ≤ 1/2) (hv : Linear ((quadraticMap c)^[j]) y a u v)
    (hl : Complex.exp L = a)
    (hs : Sheet c j L v W id m R) (he : MapsTo (external c θ ω) K W) :
    ∃ B, Disk B x (3*t/4) ∧ EqOn (R ∘ external c θ ω) B K := by
  have ht := zone hc θ hw (by linarith [h.positive] : 0 < 3*t/4) h.height
    ((mul_le_of_le_one_right hw.le h.ceiling).trans hw')
  have hy : y ∈ filled c := by
    by_cases hj : j = 0
    · have h₀ : deriv ((quadraticMap c)^[j]) y = 1 := by rw [hj,iterate_zero,deriv_id]
      rw [multiplier hv ((differentiable_quadraticMap c).iterate j)] at h₀
      have := hv.expands
      simp [h₀] at this
    exact Tuning.cycle_filled (Nat.pos_of_ne_zero hj)
      (show IsPeriodicPt (quadraticMap c) j y from StabilizedBranches.returns hv)
  have hn : ∀ w ∈ ball x (3*t/4), external c θ ω w ≠ (quadraticMap c)^[m] y := by
    intro w hh h'
    exact escape hc θ hw (in_upper h.height hh) (h'.symm ▸ (filled_iter_iff c y m).mpr hy)
  obtain ⟨B,hB,hk⟩ := PhysicalInversion.side_branch hv hl hs ht hn (h.small h.center) (he h.center)
  exact ⟨B,⟨by linarith [h.positive],hB.analytic,hB.injective ht.injective⟩,
    hk K h.small h.connected h.center he⟩

def interiorDisk (B : ℂ → ℂ) (x : ℂ) (t : ℝ) := patch B x (t/8)
def multiplierCost : ℝ := 17^(2^4:ℕ)
def variationBound (B : ℂ → ℂ) (x : ℂ) (t : ℝ) := multiplierCost * ‖deriv B x‖ * t

theorem small_disk (ht : 0 < t) (h : Disk B x (3*t/4)) (hy : y ∈ closedBall x (5*t/8)) :
    Disk B y (t/8) := by
  have hh : ball y (t/8) ⊆ ball x (3*t/4) := fun z hz =>
    mem_ball.mpr ((dist_triangle z y x).trans_lt (by linarith [mem_ball.mp hz,mem_closedBall.mp hy]))
  exact ⟨by linarith,h.analytic.mono hh,h.injective.mono hh⟩

theorem local_bound (ht : 0 < t) (h : Disk B x (3*t/4))
    (hy : y ∈ closedBall x (5*t/8)) (hz : z ∈ closedBall x (5*t/8)) :
    dist (B z) (B y) ≤ multiplierCost * ‖deriv B x‖ * dist z y := by
  have hm := mem_closedBall_self (by linarith : 0 ≤ 5*t/8) (x := x)
  rw [dist_eq_norm,dist_eq_norm]
  refine Convex.norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (h.analytic _ (mem_ball.mpr
      ((mem_closedBall.mp hw).trans_lt (by linarith)))).differentiableAt)
    ?_ (convex_closedBall x _) hy hz
  intro w hw
  exact LayerDistortion.chain (convex_closedBall x _) (fun _ => small_disk ht h) hm hw
    (k := 4) (by rw [dist_comm];linarith [mem_closedBall.mp hw])

end LeanLibrary.ExteriorPiece
