module

public import LeanLibrary.ComplexDynamics.RescaledWindows.Result

/-! Turn a wide vertical strip into an injective target by delaying the clock. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DelayedRayTargets



open Complex Function Set Filter Metric Topology
open LeanLibrary.SchlichtDiskBounds
variable {U : Set ℂ} {F : ℕ → ℂ → ℂ} {u x y z : ℂ} {r : ℝ}

open LeanLibrary.SchlichtCollapse

open LeanLibrary.MultiplierRegularity LeanLibrary.Surgery
variable {c w y₀ : ℂ} {Y B D : ℂ → ℂ} {m n : ℕ}

open LeanLibrary.RegularPullbacks LeanLibrary.LiftDifferentials LeanLibrary.PeriodExtension LeanLibrary.KoenigsGerms

variable {p : ℕ} {a M : ℂ} {κ V : ℂ → ℂ}

open LeanLibrary.StabilizedBranches

open LeanLibrary.SheetGerms LeanLibrary.PeriodTiles LeanLibrary.SquaringPolygon LeanLibrary.ExteriorPolygon

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.ExternalEscape
open LeanLibrary.ExternalPotential LeanLibrary.MandelbrotConnected LeanLibrary.ExteriorWedges
variable {G : ℂ → ℂ} {β : ℂ}

open LeanLibrary.ExteriorSheets LeanLibrary.OrderedExteriorLift
open LeanLibrary.RayScalingEnds LeanLibrary.SideRectangles
variable {k j l : ℕ} {i : ℤ} {R : ℝ}

/-- k is the number of earlier iterates. i is the choice of branch.
Do not reduce the angle of the input modulo one. -/
def retreat (k : ℕ) (i : ℤ) (z : ℂ) := (z+i*I)/(2:ℂ)^k

theorem retreat_re (k : ℕ) (i : ℤ) (z : ℂ) : (retreat k i z).re = z.re/(2:ℝ)^k := by
  rw [retreat,← ofReal_ofNat (n:=2),← ofReal_pow,div_ofReal_re]
  simp

theorem retreat_im (k : ℕ) (i : ℤ) (z : ℂ) : (retreat k i z).im = (z.im+i)/(2:ℝ)^k := by
  rw [retreat,← ofReal_ofNat (n:=2),← ofReal_pow,div_ofReal_im]
  simp

theorem positive (hz : 0 < z.re) (k : ℕ) (i : ℤ) : 0 < (retreat k i z).re := by
  rw [retreat_re]
  positivity

theorem analytic (k : ℕ) (i : ℤ) (z : ℂ) : AnalyticAt ℂ (retreat k i) z :=
  (analyticAt_id.add analyticAt_const).div analyticAt_const (by norm_num)

theorem forward (h : ExteriorChart c G) (hz : 0 < z.re) (k : ℕ) (i : ℤ) :
    (quadraticMap c)^[k] (point G (retreat k i z)) = point G z := by
  rw [ExteriorPolygon.iterate h (positive hz _ _) k,advance,retreat,mul_div_cancel₀ _ (by norm_num)]
  exact congrArg (externalPoint G) (wire_diff.mpr ⟨i,rfl⟩)

theorem backwards (h : ExteriorChart c G) (hz : 0 < z.re)
    (hy : (quadraticMap c)^[k] y = point G z) :
    ∃ i : ℤ, y = point G (retreat k i z) := by
  have he : y ∈ outside c := by
    refine outside_iff.mpr (fun hn => outside_iff.mp (exterior h hz) ?_)
    rw [← hy]
    exact (filled_iter_iff c y k).mpr hn
  obtain ⟨w,hw,rfl⟩ := ExteriorPolygon.cover h he
  rw [ExteriorPolygon.iterate h hw k] at hy
  have hh : 0 < (advance k w).re := by rw [advance_re];positivity
  obtain ⟨i,hi⟩ := wire_diff.mp (wire_equal.mpr ((point_equal h hh hz).mp hy))
  refine ⟨i,congrArg (point G) ?_⟩
  rw [retreat,← hi,advance,mul_div_cancel_left₀ _ (by norm_num)]

theorem univalent (h : ExteriorChart c G) (hz : 0 < z.re) (hw : 0 < w.re)
    (hl : |z.im-w.im| < (2:ℝ)^k)
    (he : point G (retreat k i z) = point G (retreat k i w)) : z = w := by
  obtain ⟨h₁,h₂⟩ := (point_equal h (positive hz _ _) (positive hw _ _)).mp he
  rw [retreat_re,retreat_re] at h₁
  rw [retreat_im,retreat_im,Int.fract_eq_fract] at h₂
  obtain ⟨r,hr⟩ := h₂
  rw [← sub_div,add_sub_add_right_eq_sub] at hr
  have hh : |r| < (1:ℤ) := by
    have hu : |(r:ℝ)| < 1 := by
      rw [← hr,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^k)]
      exact (div_lt_one (by positivity)).mpr hl
    exact_mod_cast hu
  obtain rfl : r = 0 := by rw [abs_lt] at hh;omega
  rw [Int.cast_zero,div_eq_zero_iff] at hr
  exact Complex.ext ((div_left_inj₀ (by positivity : (2:ℝ)^k ≠ 0)).mp h₁)
    (sub_eq_zero.mp (hr.resolve_right (by positivity)))

end LeanLibrary.DelayedRayTargets
