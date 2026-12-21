module

public import LeanLibrary.ComplexDynamics.SeparatedRotation.Cut

/-! Both sheets over the safe region lift away from the real axis. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SeparatedRotation

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

theorem safe_slit (hz : safe z) : z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  exact hz.2.imp_right fun h he => by rw [he,abs_zero] at h;linarith

theorem real_misses (hz : 0 ≤ z.re) (hi : z.im = 0) : -4/z ∉ slitPlane := by
  rw [mem_slitPlane_iff,div_re,div_im]
  norm_num [hi]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (normSq_nonneg _)

theorem imaginary_ne (hz : project z ∈ slitPlane) : z.im ≠ 0 := by
  intro hi
  exact real_misses (z := z^2) (by rw [sq,mul_re,hi,zero_mul,sub_zero];exact mul_self_nonneg _)
    (by rw [sq,mul_im,hi];ring) hz

theorem imaginary_quad (hu : u ∈ X) (hh : safe (project u)) : (stepQ u).im ≠ 0 := by
  intro he
  have hc := safe_slit hh
  rw [project,← stepQ_projects hu] at hc
  apply real_misses _ _ hc
  · norm_num [Qzero,sq,he,mul_re,mul_im]
    nlinarith [sq_nonneg ((stepQ u).re^2)]
  · norm_num [Qzero,sq,he,mul_re,mul_im]

theorem branch_off_axis (hg : Branch f S g) (hu : u ∈ X) (hh : safe (project u)) :
    (g u).im ≠ 0 := by
  rcases hg.chosen with ⟨_,rfl⟩|⟨φ,hφ,rfl⟩
  · exact imaginary_quad hu hh
  exact imaginary_ne (safe_pre hφ.normal hu hh)

end LeanLibrary.SeparatedRotation
