module

public import LeanLibrary.ComplexDynamics.SheetVertex.Result

/-! The inverse germ normalized at zero agrees on the whole slit window. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalEdge

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.SheetVertex
open LeanLibrary.SheetSign LeanLibrary.MarkedBlock
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

theorem window_connected : IsPreconnected CriticalInverse.window := by
  have hc : StarConvex ℝ (0:ℂ) cut := by
    intro y hy a b ha hb he
    rw [cut,mem_ofPred_eq,mem_slitPlane_iff] at hy ⊢
    rw [smul_zero,zero_add,sub_re,sub_im,smul_re,smul_im,smul_eq_mul,smul_eq_mul]
    rw [sub_re,sub_im] at hy
    norm_num [criticalValue] at hy ⊢
    rcases hy with hy|hy
    · left;nlinarith [mul_nonneg hb hy.le]
    · rcases hb.eq_or_lt with hh|hh
      · left;rw [← hh];norm_num
      · exact Or.inr ⟨hh.ne',hy⟩
  exact ((hc.inter ((convex_ball (0:ℂ) (1/5:ℝ)).starConvex
    (mem_ball_self (by norm_num)))).isPathConnected zero_window).isConnected.isPreconnected

theorem principal_unique {T : Set ℂ} (h : Principal f S G) (k : Principal f T H) :
    EqOn G H CriticalInverse.window := by
  apply h.analytic.eqOn_of_preconnected_of_eventuallyEq k.analytic window_connected zero_window
  have hp := k.local_left
  rw [← h.origin] at hp
  filter_upwards [window_open.eventually_mem zero_window,
    (h.analytic _ zero_window).continuousAt.eventually hp] with z hz he
  rw [h.right z hz] at he;exact he.symm

theorem primary_cubic (hu : u ∈ X) (hr : 0 < u.re) (hn : u.im ≠ 0) :
    RepellingSheet.pre u = cubic (u^2) := by
  let v := RepellingSheet.pre u - sourcePoint
  have hv : 0 < v.re := by
    have hh := RepellingSheet.primary hr
    norm_num [v,sourcePoint];linarith
  have he : ramified v = u^2-criticalValue := by
    rw [eq_sub_iff_add_eq,← translate_model]
    unfold v;rw [sub_add_cancel,pre_equation (on_base hu)]
  have hs : v ∈ sheet := by
    refine ⟨hv,?_⟩
    have hi : 0 < v.im*u.im := by
      simpa [v,sourcePoint] using pre_sign hu hn
    have ht := congrArg Complex.im he
    rw [(CriticalInverse.parts v).2,sub_im (u^2),sq u,mul_im,show criticalValue.im = 0 by
      norm_num [criticalValue]] at ht
    apply sub_pos.mp
    apply pos_of_mul_pos_right _ hi.le
    linarith [congrArg (fun x : ℝ => x*u.im) ht,mul_pos hr (sq_pos_of_ne_zero hn)]
  rw [cubic,← he,CriticalInverse.root_left hs];exact (sub_add_cancel _ _).symm

theorem primary_quad (hu : u ∈ X) (hr : 0 < u.re) (hy : u^2 ∈ CriticalInverse.window) :
    stepQ u ^ 2 = quadratic (u^2) := by
  rw [stepQ,Complex.sq_sqrt,preQ,quadratic]
  have hs : signedRoot u ^ 2 = (Complex.sqrt (1 + 27/4 * u^2))^2 := by
    rw [Complex.sq_sqrt,signedRoot_sq hu]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hh|hh
  · rw [hh]
  have hp := signed_positive hu hr
  rw [hh,neg_re] at hp
  linarith [(Complex.sqrt_re_pos_iff _).mpr (quadratic_slit hy.1)]

theorem primary_choice (hg : Branch f S g) (hp : Principal f S G)
    (hu : u ∈ X) (hr : 0 < u.re) (hn : u.im ≠ 0) (hy : u^2 ∈ CriticalInverse.window) :
    g u ^ 2 = G (u^2) := by
  rcases hg.chosen with ⟨rfl,rfl⟩|⟨φ,hφ,rfl⟩
  · rw [primary_quad hu hr hy,principal_unique principal_quadratic hp hy]
  · rw [step_sq φ hu,primary_cubic hu hr hn,← principal_unique (principal_cubic hφ) hp hy]
    rfl

end LeanLibrary.CriticalEdge
