module

public import LeanLibrary.ComplexDynamics.SeparatedRotation.Result

/-! The two upper-half-plane solutions of the lifted cubic. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PullbackPair

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

/-- Over the upper half-plane of sheet coordinates, keep the two roots
with positive imaginary part. This chart includes the double point. -/
def patch := {v : ℂ | 0 < v.im ∧ 0 < (cover v).im}

theorem patch_open : IsOpen patch := by
  have hc : Continuous cover := continuous_iff_continuousAt.mpr fun z => (analytic_cover z).continuousAt
  exact (isOpen_lt (continuous_const (y := 0)) continuous_im).inter
    (isOpen_lt (continuous_const (y := 0)) (continuous_im.comp hc))

theorem patch_bound (hv : v ∈ patch) : v.im^2 < 1+3*v.re^2 := by
  have hh := hv.2
  rw [(cover_parts v).2] at hh
  exact sub_pos.mp (pos_of_mul_pos_right hh hv.1.le)

def discr (v : ℂ) := 4 + 3*v^2

def companion (v : ℂ) := (I*Complex.sqrt (discr v)-v)/2

theorem discr_slit (hv : v ∈ patch) : discr v ∈ slitPlane := by
  have hi := patch_bound hv
  rw [mem_slitPlane_iff,discr]
  norm_num [sq,mul_re,mul_im]
  by_cases hh : v.re = 0
  · left;rw [hh] at hi ⊢; nlinarith
  · right
    have hm := mul_ne_zero hh hv.1.ne'
    intro ht
    apply hm;linarith

theorem companion_analytic : AnalyticOnNhd ℂ companion patch := by
  intro v hv
  have hs := differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane
  have hd : AnalyticAt ℂ discr v :=
    analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))
  exact ((analyticAt_const.mul ((hs _ (discr_slit hv)).comp hd)).sub analyticAt_id).div_const

theorem companion_relation (v : ℂ) :
    1+v^2+v*companion v+companion v^2 = 0 := by
  have he := Complex.sq_sqrt (discr v)
  unfold companion
  rw [discr] at he ⊢
  linear_combination -1/4 * he + (Complex.sqrt (4+3*v^2))^2/4 * I_sq

theorem companion_eq (v : ℂ) : cover (companion v) = cover v := by
  unfold cover
  linear_combination (companion v - v)*companion_relation v

theorem discr_lower (hv : v ∈ patch) : v.im < (Complex.sqrt (discr v)).re := by
  let s := Complex.sqrt (discr v)
  have he : s^2 = discr v := Complex.sq_sqrt _
  have hp : 0 < s.re := (Complex.sqrt_re_pos_iff _).mpr (discr_slit hv)
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  norm_num [sq,mul_re,mul_im,discr] at hr hi
  change v.im < s.re
  by_contra! h
  have hs : s.re*s.im = 3*v.re*v.im := by linarith
  have ht : 9*v.re^2 ≤ s.im^2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hv.1)
    rw [show 9*v.re^2*v.im^2 = (3*v.re*v.im)^2 by ring,← hs,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h 2) (sq_nonneg _)
  nlinarith [patch_bound hv]

theorem companion_mem (hv : v ∈ patch) : companion v ∈ patch := by
  refine ⟨?_,by rw [companion_eq];exact hv.2⟩
  have hh := discr_lower hv
  rw [companion]
  norm_num [mul_im,div_im]
  linarith

theorem pair_only (hv : v ∈ patch) (hw : 0 < w.im) (he : cover w = cover v) :
    w = v ∨ w = companion v := by
  have hc : (w-v)*(w-companion v)*(w+v+companion v) = 0 := by
    unfold cover at he
    linear_combination he - (w-v) * companion_relation v
  have hn : w+v+companion v ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    rw [add_im,add_im,zero_im] at hh
    linarith [hv.1,(companion_mem hv).1]
  simpa only [mul_eq_zero,sub_eq_zero] using (mul_eq_zero.mp hc).resolve_right hn

theorem involution (hv : v ∈ patch) : companion (companion v) = v := by
  have hw := companion_mem hv
  have he : (companion (companion v)-v)*(companion (companion v)+v+companion v) = 0 := by
    linear_combination companion_relation (companion v) - companion_relation v
  have hn : companion (companion v)+v+companion v ≠ 0 := by
    intro hh
    have hl := congrArg Complex.im hh
    rw [add_im,add_im,zero_im] at hl
    linarith [(companion_mem hw).1,hv.1,hw.1]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)

end LeanLibrary.PullbackPair
