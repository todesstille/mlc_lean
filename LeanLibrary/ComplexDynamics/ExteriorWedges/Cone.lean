module

public import LeanLibrary.ComplexDynamics.NegligibleSeams.Result

/-! Part I §6. Quantitative angular landing at both ends of the model cell. -/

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

/-- Disks as large as their height are admissible below half a turn. -/
theorem point_disk (h : ExteriorChart c G) (hz : 0 < z.re) (hh : z.re ≤ 1/2) :
    Disk (point G) z z.re := by
  have hp (w : ℂ) (hw : w ∈ ball z z.re) : 0 < w.re := by
    have hs := (abs_re_le_norm (w-z)).trans_lt (show ‖w-z‖ < z.re by
      rwa [← dist_eq_norm])
    rw [sub_re,abs_lt] at hs
    linarith
  refine ⟨hz,fun w hw => point_analytic h (hp w hw),?_⟩
  intro u hu v hv he
  obtain ⟨hr,ht⟩ := (point_equal h (hp u hu) (hp v hv)).mp he
  obtain ⟨k,hk⟩ := Int.fract_eq_fract.mp ht
  have hd : |u.im-v.im| < 1 := by
    have hm := abs_im_le_norm (u-v)
    rw [sub_im,← dist_eq_norm] at hm
    exact hm.trans_lt ((dist_triangle_right u v z).trans_lt (by
      linarith [mem_ball.mp hu,mem_ball.mp hv]))
  rw [hk,abs_lt] at hd
  have h₀ : (-1:ℤ) < k := by exact_mod_cast hd.1
  have h₁ : k < (1:ℤ) := by exact_mod_cast hd.2
  rw [show k = 0 by omega,Int.cast_zero] at hk
  exact Complex.ext hr (sub_eq_zero.mp hk)

/-- Two half-radius moves suffice for the complete 45 degree cone. -/
theorem cone_bound (h : ExteriorChart c G) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hz : z.re = t) (hi : |z.im| ≤ t) :
    dist (point G z) (point G t) ≤ 288 * dist (point G ((t+t/2:ℝ):ℂ)) (point G t) := by
  let v : ℂ := (t:ℂ)+(z.im:ℂ)/2 * I
  have hv : v.re = t := by simp [v]
  have hw : v.im = z.im/2 := by simp [v]
  have h₁ : dist v (t:ℂ) ≤ t/2 := by
    rw [Complex.dist_of_re_eq (hv.trans (ofReal_re _).symm),hw,ofReal_im,Real.dist_eq,
      sub_zero,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have h₂ : dist z v ≤ t/2 := by
    rw [Complex.dist_of_re_eq (hz.trans hv.symm),hw,Real.dist_eq,show z.im-z.im/2 = z.im/2 by ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have h₃ : dist ((t+t/2:ℝ):ℂ) (t:ℂ) = t/2 := by
    rw [dist_eq_norm,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs,add_sub_cancel_left,abs_of_pos (by positivity)]
  have dt : Disk (point G) (t:ℂ) t := point_disk h (z:=(t:ℂ)) ht ht'
  have dv := point_disk h (z:=v) (by rwa [hv]) (by rwa [hv])
  rw [hv] at dv
  have ha := (dt.radial h₁).2
  have hb := (dv.radial h₂).2
  have hc := (dt.radial h₃.le).1
  rw [h₃] at hc
  have he := (div_le_iff₀ dt.center).mp (dt.ratio h₁).2.1
  refine (dist_triangle _ (point G v) _).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left h₁ (norm_nonneg (deriv (point G) (t:ℂ))),
    mul_le_mul_of_nonneg_left h₂ (norm_nonneg (deriv (point G) v)),
    mul_le_mul_of_nonneg_right he ht.le]

end LeanLibrary.ExteriorWedges
