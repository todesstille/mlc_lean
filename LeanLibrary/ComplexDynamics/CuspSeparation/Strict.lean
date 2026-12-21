module

public import LeanLibrary.ComplexDynamics.CuspSeparation.Log

/-! CuspSeparation — Strict. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CuspSeparation

open Complex Function Set Filter Metric Topology
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.CuspInterior
variable {z w u v : ℂ} {r B : ℝ} {S : Set ℂ} {n : ℕ}

def corr (z : ℂ) := Complex.log (2-z)

theorem slit (hz : ‖z‖ ≤ 1) : 2-z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (zero_lt_one.trans_le (real_side hz)))

theorem corr_cont (hz : ‖z‖ ≤ 1) : ContinuousAt corr z :=
  (continuousAt_clog (slit hz)).comp (f := fun z => 2-z) (by fun_prop)

theorem strict (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hn : z ≠ w) :
    ‖corr z-corr w‖ < ‖z-w‖ := by
  have he : 2-z ≠ 2-w := by simpa using hn
  by_cases hh : 1 < (2-z).re
  · simpa only [corr,sub_sub_sub_cancel_left,norm_sub_rev w z] using
      log_strict_right hh (real_side hw) he
  have hi : 1 < (2-w).re := lt_of_not_ge fun h =>
    hn ((tangent hz (le_of_not_gt hh)).trans (tangent hw h).symm)
  rw [norm_sub_rev]
  simpa only [corr,sub_sub_sub_cancel_left] using log_strict_right hi (real_side hz) he.symm

theorem weak (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖corr z-corr w‖ ≤ ‖z-w‖ := by
  rcases eq_or_ne z w with rfl|hn
  · simp
  exact (strict hz hw hn).le

theorem distance (hz : z.re ≤ 0) (hw : w.re ≤ 0) :
    ‖Complex.exp z-Complex.exp w‖ ≤ ‖z-w‖ := by
  have h := (convex_halfSpace_re_le 0).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (Complex.hasDerivAt_exp t).differentiableAt) (C := 1)
    (fun t ht => by rw [(Complex.hasDerivAt_exp t).deriv,Complex.norm_exp]
                    exact Real.exp_le_one_iff.mpr ht) hw hz
  simpa using h

/-- Two local logarithms of the same continuous function differ by
a constant, including for a non-path-connected continuum. -/
theorem logarithms {A B : ℂ → ℂ} (hs : IsPreconnected S)
    (ha : ContinuousOn A S) (hb : ContinuousOn B S)
    (he : ∀ t ∈ S, Complex.exp (A t) = Complex.exp (B t))
    (hz : z ∈ S) (hw : w ∈ S) :
    A z-A w = B z-B w := by
  let d (t : ℂ) := A t - B t
  have hd : ContinuousOn d S := ha.sub hb
  have hr (t) (ht : t ∈ S) : d t ∈ range (fun k : ℤ => k * (2*(Real.pi:ℂ)*I)) := by
    obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (he t ht)
    exact ⟨k,by unfold d;rw [hk];ring⟩
  have hc := ((countable_range (fun k : ℤ => k * (2*(Real.pi:ℂ)*I))).image
    (fun p => ‖p-d z‖)).dense_compl ℝ
  by_contra hn
  have hi : d w ≠ d z := fun h => hn (by unfold d at h;linear_combination -h)
  obtain ⟨a,hn',hi'⟩ := hc.exists_between (norm_sub_pos_iff.mpr hi)
  obtain ⟨t,ht,hte⟩ := hs.intermediate_value hz hw (hd.sub continuousOn_const).norm
    (show a ∈ Icc ‖d z-d z‖ ‖d w-d z‖ from ⟨by simpa using hi'.1.le,hi'.2.le⟩)
  exact hn' ⟨d t,hr t ht,hte⟩

end LeanLibrary.CuspSeparation
