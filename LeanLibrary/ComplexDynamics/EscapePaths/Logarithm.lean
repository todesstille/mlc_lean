module

public import LeanLibrary.ComplexDynamics.EscapePaths.Univalent

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

variable {L : ℂ → ℂ}

theorem Branch.logarithm (h : Branch F D k g r) (s : Sheet F D) (hu : u ∈ high r) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (high r) ∧ ∀ z ∈ high r, target (L z) = g z := by
  obtain ⟨H,hH,_,he⟩ := lift_turn (high_open r) (high_convex r) h.hol
    (fun _ hz => (h.exit hz).param s) hu (HornContinuation.projects ((h.exit hu).param s))
  refine ⟨fun z => -H z, fun z hz => (hH _ hz).neg, fun z hz => ?_⟩
  rw [target,neg_neg,he z hz]

structure Logarithm (L : ℂ → ℂ) (r : ℝ) : Prop where
  hol : AnalyticOnNhd ℂ L (high r)
  bound : ∀ z ∈ high r, (z.im-r) * ‖deriv L z‖ ≤ 2

theorem Branch.log_deriv_of_inj (h : Branch F D k g r) (s : Sheet F D) (hi : InjOn g (high r))
    (hu : u ∈ high r) :
    (u.im-r) * ‖deriv g u‖ ≤ 4 * ‖g u‖ := by
  have hr : 0 < u.im-r := sub_pos.mpr hu
  have hB : ball u (u.im-r) ⊆ high r := by
    intro w hw
    have hh := (abs_im_le_norm (w-u)).trans_lt (by rwa [← dist_eq_norm])
    rw [sub_im] at hh
    change r < w.im
    linarith [(abs_lt.mp hh).1]
  have hg : Disk g u (u.im-r) := ⟨hr,h.hol.mono hB,hi.mono hB⟩
  by_contra! hlt
  obtain ⟨z,hz,he⟩ := MarkedHorn.quarter (y := 0) hg (by rw [zero_sub,norm_neg]; linarith)
  exact (h.exit (hB hz)).param s he

theorem Branch.log_deriv (h : Branch F D k g r) (s : Sheet F D) (hd : NoPuncture D)
    (hu : u ∈ high r) :
    (u.im-r) * ‖deriv g u‖ ≤ 4 * ‖g u‖ :=
  h.log_deriv_of_inj s (h.univalent s hd) hu

theorem Branch.control_of_inj (h : Branch F D k g r) (s : Sheet F D) (hi : InjOn g (high r))
    (hl : AnalyticOnNhd ℂ L (high r)) (he : ∀ z ∈ high r, target (L z) = g z) :
    Logarithm L r := by
  refine ⟨hl,?_⟩
  intro z hz
  have ht := (((hl z hz).differentiableAt.hasDerivAt.neg).const_mul kappa).cexp
  have hh : HasDerivAt g (target (L z) * (kappa * -deriv L z)) z :=
    ht.congr_of_eventuallyEq (((high_open r).eventually_mem hz).mono fun _ h => (he _ h).symm)
  have hc := h.log_deriv_of_inj s hi hz
  rw [hh.deriv,he z hz,norm_mul,norm_mul,norm_neg] at hc
  have hpos := norm_pos_iff.mpr ((h.exit hz).param s)
  have hq : (z.im-r)*‖deriv L z‖*‖kappa‖ ≤ 4 :=
    le_of_mul_le_mul_right (by linarith) hpos
  nlinarith [kappa_size.1,show 0 ≤ (z.im-r)*‖deriv L z‖ from
    mul_nonneg (sub_nonneg.mpr (le_of_lt hz)) (norm_nonneg _)]

theorem Branch.control (h : Branch F D k g r) (s : Sheet F D) (hd : NoPuncture D)
    (hl : AnalyticOnNhd ℂ L (high r)) (he : ∀ z ∈ high r, target (L z) = g z) :
    Logarithm L r :=
  h.control_of_inj s (h.univalent s hd) hl he

end LeanLibrary.EscapePaths
