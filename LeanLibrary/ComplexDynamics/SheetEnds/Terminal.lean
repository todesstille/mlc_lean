module

public import LeanLibrary.ComplexDynamics.ExteriorSheets.Result

/-! Continuation of each logarithmic sheet over the tip of the polygon. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetEnds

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

open LeanLibrary.ExteriorSheets

variable {W : Set ℂ} {t s : ℝ} {i : Family c p M V G}

def tip : ℂ := I/2
def endSet (t : ℝ) := polygon ∩ {z | z.re < t}

theorem axis_end (ht : t ≤ SquaringPolygon.height) (hs : 0 < s) (hs' : s < t) :
    (s:ℂ)+I/2 ∈ endSet t :=
  ⟨axis hs (hs'.trans_le ht), by simpa [mem_ofPred_eq] using hs'⟩

theorem convex_end (ht : t ≤ SquaringPolygon.height/2) : Convex ℝ (endSet t) := by
  have hc : ∀ z ∈ endSet t, z.im-1/2 < z.re ∧ -(z.im-1/2) < z.re := by
    rintro z ⟨hz,hs⟩
    have hh := abs_lt.mp (hz.2.2.2.2.resolve_left
      (not_lt.mpr ((show z.re < t from hs).le.trans ht)))
    exact ⟨hh.2,by linarith⟩
  intro x hx y hy a b ha hb he
  obtain ⟨hx₁,hx₂⟩ := hc x hx
  obtain ⟨hy₁,hy₂⟩ := hc y hy
  rcases hx with ⟨⟨hx,hx',hi,hj,_⟩,hx₃⟩
  rcases hy with ⟨⟨hy,hy',hk,hl,_⟩,hy₃⟩
  change x.re < t at hx₃
  change y.re < t at hy₃
  have hp {s t u v : ℝ} (hs : s < t) (ht : u < v) : a*s + b*u < a*t + b*v := by
    rcases ha.eq_or_lt with h|h
    · have h' : b = 1 := by linarith
      simpa [← h,h'] using ht
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hs h) (mul_le_mul_of_nonneg_left ht.le hb)
  simp only [endSet,polygon,mem_inter_iff,mem_ofPred_eq,add_re,add_im,smul_re,smul_im,smul_eq_mul]
  have hw : a*x.re+b*y.re < t := by nlinarith [hp hx₃ hy₃]
  refine ⟨⟨by simpa using hp hx hy,by unfold SquaringPolygon.height at *;linarith,
    hp hi hk,by linarith [hp hj hl],Or.inr (abs_lt.mpr ⟨?_,?_⟩)⟩,hw⟩
  · linarith [hp hx₂ hy₂]
  · linarith [hp hx₁ hy₁]

theorem closed_shape (hz : z ∈ closure polygon) : z = tip ∨ z ∈ slit := by
  have hs : polygon ⊆ {w : ℂ | 0 ≤ w.re ∧ w.re ≤ w.im ∧ w.im ≤ 1-w.re ∧
      (SquaringPolygon.height/2 ≤ w.re ∨ |w.im-1/2| ≤ w.re)} := by
    rintro w ⟨hw,_,hi,hj,hk⟩
    exact ⟨hw.le,hi.le,hj.le,hk.imp LT.lt.le LT.lt.le⟩
  obtain ⟨hr,hh,hk,hl⟩ := closure_minimal hs ((isClosed_le continuous_const continuous_re).inter
    ((isClosed_le continuous_re continuous_im).inter
    ((isClosed_le continuous_im (continuous_const.sub continuous_re)).inter
    ((isClosed_le continuous_const continuous_re).union
    (isClosed_le (continuous_im.sub continuous_const).abs continuous_re))))) hz
  rcases hr.eq_or_lt with he|he
  · have hi := hl.resolve_left (by unfold SquaringPolygon.height;linarith)
    left
    apply Complex.ext
    · simpa [tip] using he.symm
    · have := abs_le.mp hi
      simp [tip]
      linarith
  · exact Or.inr ⟨he,he.trans_le hh,by linarith⟩

end LeanLibrary.SheetEnds
