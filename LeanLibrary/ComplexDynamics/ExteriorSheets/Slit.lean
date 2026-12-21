module

public import LeanLibrary.ComplexDynamics.SheetGerms.Result

/-! Canonical model sheets on the slit exterior. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorSheets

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

def anchor : ℂ := 1/16 + I/2

theorem in_polygon : anchor ∈ polygon := by
  simpa only [anchor,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
    axis (by norm_num : (0:ℝ) < 1/16) (by norm_num [SquaringPolygon.height])

theorem slit_convex : Convex ℝ slit := by
  intro x hx y hy a b ha hb he
  rcases hx with ⟨h₁,h₂,h₃⟩
  rcases hy with ⟨h₄,h₅,h₆⟩
  have hp {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : 0 < a*s + b*t := by
    rcases ha.eq_or_lt with h|h
    · have h' : b = 1 := by linarith
      rw [← h,h']
      simpa using ht
    · exact add_pos_of_pos_of_nonneg (mul_pos h hs) (mul_nonneg hb ht.le)
  simp only [slit,mem_ofPred_eq,add_re,add_im,smul_re,smul_im,smul_eq_mul]
  exact ⟨hp h₁ h₄,hp h₂ h₅,by linarith [hp (sub_pos.mpr h₃) (sub_pos.mpr h₆)]⟩

theorem target (h : ExteriorChart c G) (hc : c ∈ filled c) : Target c slit (point G) := by
  refine ⟨(isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)),
    slit_convex.isSimplyConnected ⟨anchor,in_slit in_polygon⟩,fun _ hz =>
      point_analytic h hz.1,slit_injective h,?_⟩
  intro z hz n he
  exact outside_iff.mp (exterior h hz.1) (he.symm ▸ (filled_iter_iff c c n).mpr hc)

theorem no_cycle (h : ExteriorChart c G) (hu : u ∈ filled c) (m : ℕ) :
    ∀ z ∈ slit, point G z ≠ (quadraticMap c)^[m] u := by
  intro z hz he
  exact outside_iff.mp (exterior h hz.1) (he.symm ▸ (filled_iter_iff c u m).mpr hu)

def Family (c : ℂ) (p : ℕ) (M : ℂ) (V G : ℂ → ℂ) :=
  {i : ℕ × ℂ // i.1 < p ∧ i.2.im ∈ Ico 0 (2*Real.pi) ∧
    ∃ B, Sheet c p M V slit (point G) i.1 B ∧ B anchor = i.2}

def branch (i : Family c p M V G) : ℂ → ℂ := i.property.2.2.choose

theorem sheet (i : Family c p M V G) :
    Sheet c p M V slit (point G) i.val.1 (branch i) :=
  i.property.2.2.choose_spec.1

theorem based (i : Family c p M V G) : branch i anchor = i.val.2 :=
  i.property.2.2.choose_spec.2

def domain (i : Family c p M V G) : Set ℂ := branch i '' polygon

end LeanLibrary.ExteriorSheets
