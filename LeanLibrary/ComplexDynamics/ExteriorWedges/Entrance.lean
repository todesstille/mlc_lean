module

public import LeanLibrary.ComplexDynamics.ExteriorWedges.Landing

/-! ExteriorWedges — Entrance. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorWedges

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
variable {x y t s : ℝ} {w z : ℂ} {n m : ℕ} {k : ℤ}

open LeanLibrary.SquaringPolygon

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.ExternalEscape
variable {c e u v : ℂ} {G : ℂ → ℂ}

open LeanLibrary.ExteriorPolygon
open LeanLibrary.LiftDifferentials LeanLibrary.PeriodExtension LeanLibrary.KoenigsGerms
variable {S : Set ℂ} {f g U V : ℂ → ℂ} {M a b : ℂ}

open LeanLibrary.NegligibleSeams

open LeanLibrary.SchlichtDiskBounds LeanLibrary.CanonicalFixedMarks
open LeanLibrary.ExternalPotential LeanLibrary.MandelbrotConnected
variable {r δ ε : ℝ} {β : ℂ}

theorem low_outside (h : ExteriorChart c G) (hl : Lands G 1 β) (he : 0 < ε) :
    ∃ δ > 0, ∀ w ∈ outside c, potential c w < δ → w ∉ side G → dist w β < ε := by
  obtain ⟨r,hr,hg⟩ := cone_lands h hl he
  let t := min r SquaringPolygon.height
  have ht := lt_min hr (show 0 < SquaringPolygon.height by unfold SquaringPolygon.height;norm_num)
  refine ⟨2*Real.pi*t,mul_pos (by positivity) ht,fun w hw hp hn => ?_⟩
  obtain ⟨z,hz,rfl⟩ := cover h hw
  obtain ⟨hs,hd⟩ := ray_arg (direction_norm z.im) (show 0 < 2*Real.pi*z.re by positivity)
  rw [point_ray,(ray_potential h.toExternalSeries hs hd).2] at hp
  have ha := lt_of_mul_lt_mul_left hp (by positivity)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ha
  have hh (u : ℂ) (hu : u.re = z.re) (hv : |u.im| ≤ u.re)
      (hw : Int.fract u.im = Int.fract z.im) : dist (point G z) β < ε := by
    have hu' := hu.symm ▸ hz
    rw [← (point_equal h hu' hz).mpr ⟨hu,hw⟩]
    exact hg u hu' (by rwa [hu]) hv
  rw [point_side h hz] at hn
  by_cases hh' : Int.fract z.im ≤ z.re
  · exact hh (fold z) (fold_re _) (by
      rw [fold_re,fold_im,abs_of_nonneg (Int.fract_nonneg _)];exact hh') (by simp [fold_im])
  · have hh'' : 1-z.re ≤ Int.fract z.im :=
      le_of_not_gt fun hu => hn ⟨h₂,lt_of_not_ge hh',hu⟩
    refine hh (fold z-I) (by simp [fold_re]) ?_ ?_
    · rw [sub_im,fold_im,I_im,sub_re,fold_re,I_re,sub_zero,abs_le]
      constructor <;> linarith [Int.fract_lt_one z.im]
    · rw [sub_im,fold_im,I_im,Int.fract_eq_fract]
      exact ⟨-⌊z.im⌋-1,by rw [Int.fract];push_cast;ring⟩

theorem near_filled (h : ExteriorChart c G) (hl : Lands G 1 β) (hu : u ∈ filled c)
    (hn : u ≠ β) : ∀ᶠ w in 𝓝 u, w ∈ outside c → w ∈ side G := by
  have hh := dist_pos.mpr hn
  obtain ⟨δ,hd,hδ⟩ := low_outside h hl (half_pos hh)
  have he := (continuous_potential c).continuousAt (x:=u)
  filter_upwards [he.eventually (gt_mem_nhds (show potential c u < δ by
    rw [potential_zero.mpr hu];exact hd)),ball_mem_nhds u (half_pos hh)] with w hw hw' hw''
  by_contra ht
  have hp := hδ w hw'' hw ht
  linarith [dist_triangle u w β,dist_comm u w,mem_ball.mp hw']

end LeanLibrary.ExteriorWedges
