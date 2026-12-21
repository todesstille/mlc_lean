module

public import LeanLibrary.ComplexDynamics.PullbackPair.Exterior

/-! A common geometric interface for a single physical inverse in the middle block. -/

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

/-- The input of a pullback is given in physical coordinates. -/
def allowed (y : ℂ) := safe (-4/y) ∧ ‖-4/y‖ ≤ 266

theorem allowed.ne (hy : allowed y) : y ≠ 0 := by
  intro he;have hh := hy.1.1;norm_num [he] at hh

theorem allowed.slit (hy : allowed y) : -y ∈ slitPlane := by
  have hh := safe_slit hy.1
  rw [mem_slitPlane_iff,neg_re,neg_im]
  by_cases hi : y.im = 0
  · left;by_contra! h
    exact real_misses (by linarith : 0 ≤ y.re) hi hh
  exact Or.inr (neg_ne_zero.mpr hi)

structure Pulled (f : ℂ → ℂ) (S : Set ℂ) (y x : ℂ) : Prop where
  source : x ∈ S
  equation : f x = y
  slit : -4/x ∈ slitPlane
  inner : 1/20 < ‖-4/x‖
  outer : 34 ≤ ‖-4/x‖ → ‖-4/y - (-4/x) - 10‖ ≤ 5

theorem Pulled.ne (h : Pulled f S y x) : x ≠ 0 := by
  intro he;have hh := h.inner;norm_num [he] at hh

theorem Pulled.negative (h : Pulled f S y x) : -x ∈ slitPlane := by
  rw [mem_slitPlane_iff,neg_re,neg_im]
  by_cases hi : x.im = 0
  · left;by_contra! hh
    exact real_misses (by linarith : 0 ≤ x.re) hi h.slit
  exact Or.inr (neg_ne_zero.mpr hi)

theorem Pulled.radius (h : Pulled f S y x) {c R : ℝ} (hc : 10 ≤ c) (hu : c ≤ 27)
    (hr : 100 ≤ R) (hd : ‖-4/y - ↑c‖ < R) : ‖-4/x - ↑(c-10)‖ < R+5 := by
  rcases le_total 34 ‖-4/x‖ with hz | hz
  · rw [show -4/x - ↑(c-10) = (-4/y - ↑c) - (-4/y - (-4/x) - 10) by push_cast;ring]
    exact lt_of_le_of_lt (norm_sub_le _ _) (add_lt_add_of_lt_of_le hd (h.outer hz))
  · refine lt_of_le_of_lt (norm_sub_le _ _) ?_
    rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hc)]
    linarith

theorem Pulled.first (h : Pulled f S y x) (hd : ‖-4/y - 27‖ < 233) :
    ‖-4/x - 17‖ < 238 := by
  have he := h.radius (c := 27) (by norm_num) (by norm_num) (by norm_num : (100:ℝ) ≤ 233)
    (by push_cast;exact hd)
  norm_num at he;exact he

theorem Pulled.second (h : Pulled f S y x) (hd : ‖-4/y - 17‖ < 238) :
    ‖-4/x - 7‖ < 243 := by
  have he := h.radius (c := 17) (by norm_num) (by norm_num) (by norm_num : (100:ℝ) ≤ 238)
    (by push_cast;exact hd)
  norm_num at he;exact he

end LeanLibrary.PullbackPair
