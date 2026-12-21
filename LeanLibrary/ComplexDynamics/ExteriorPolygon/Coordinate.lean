module

public import LeanLibrary.ComplexDynamics.SquaringPolygon.Result

/-! Part I §§5–6. Exterior logarithms, visits and the two model sides. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorPolygon

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
variable {x y t s : ℝ} {w z : ℂ} {n m : ℕ} {k : ℤ}

open LeanLibrary.SquaringPolygon

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.ExternalEscape
variable {c e u v : ℂ} {G : ℂ → ℂ}

/-- Reciprocal exterior coordinate, in turns. -/
def wire (z : ℂ) := Complex.exp (-(2*Real.pi:ℂ)*z)

def point (G : ℂ → ℂ) (z : ℂ) := externalPoint G (wire z)

def slit : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ z.im < 1}

theorem wire_ray (z : ℂ) : wire z = radiusPoint (direction z.im) (2*Real.pi*z.re) := by
  rw [wire,radiusPoint,direction,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (2*Real.pi:ℂ) * (Complex.re_add_im z)

theorem wire_mem (hz : 0 < z.re) : wire z ∈ puncturedBall := by
  rw [wire_ray]
  exact (ray_arg (direction_norm _) (by positivity)).1

theorem point_ray (G : ℂ → ℂ) (z : ℂ) :
    point G z = dynRay G (direction z.im) (2*Real.pi*z.re) := by
  rw [point,wire_ray,dynRay]

theorem exterior (h : ExteriorChart c G) (hz : 0 < z.re) : point G z ∈ outside c :=
  h.bijective.mapsTo (wire_mem hz)

theorem wire_equal : wire z = wire w ↔ z.re = w.re ∧ Int.fract z.im = Int.fract w.im := by
  rw [wire,wire,Complex.exp_eq_exp_iff_exists_int,Int.fract_eq_fract]
  have hp : (2*Real.pi:ℂ) ≠ 0 := by exact_mod_cast (show (2:ℝ)*Real.pi ≠ 0 by positivity)
  constructor
  · rintro ⟨k,hk⟩
    have hg : z = w - k*I := by
      apply mul_left_cancel₀ (neg_ne_zero.mpr hp)
      linear_combination hk
    rw [hg]
    exact ⟨by simp,-k,by simp⟩
  · rintro ⟨hr,k,hk⟩
    have hg : z = w + k*I := by
      apply Complex.ext
      · simpa using hr
      · simp;linarith
    refine ⟨-k,?_⟩
    rw [hg]
    push_cast
    ring

theorem point_equal (h : ExteriorChart c G) (hz : 0 < z.re) (hw : 0 < w.re) :
    point G z = point G w ↔ z.re = w.re ∧ Int.fract z.im = Int.fract w.im :=
  ⟨fun he => wire_equal.mp (h.bijective.injOn (wire_mem hz) (wire_mem hw) he),
    fun he => congrArg (externalPoint G) (wire_equal.mpr he)⟩

theorem point_fold (G : ℂ → ℂ) (z : ℂ) : point G (fold z) = point G z := by
  apply congrArg (externalPoint G)
  rw [wire_equal,fold_im,fold_re]
  simp

theorem slit_injective (h : ExteriorChart c G) : InjOn (point G) slit := by
  intro z hz w hw he
  rw [point_equal h hz.1 hw.1,Int.fract_eq_self.mpr ⟨hz.2.1.le,hz.2.2⟩,
    Int.fract_eq_self.mpr ⟨hw.2.1.le,hw.2.2⟩] at he
  exact Complex.ext he.1 he.2

theorem in_slit : polygon ⊆ slit := fun _ hz => ⟨hz.1,angles hz⟩

end LeanLibrary.ExteriorPolygon
