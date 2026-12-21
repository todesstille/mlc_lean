module

public import LeanLibrary.ComplexDynamics.BasinTransit.FinalPart

/-! BasinTransit — Pair. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BasinTransit

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

open LeanLibrary.TransitOrigin LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.OuterBridge
open LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
variable {c : ℂ} {B ε : ℝ} {K : Set ℂ}

open LeanLibrary.FlightVariation LeanLibrary.TransitGreen LeanLibrary.MeridianArc
variable {u v X : ℕ → ℂ} {w t s : ℂ} {R : ℝ} {k j : ℕ}

open LeanLibrary.FlightTransport
variable {d : ℂ} {J : ℕ}

theorem late_fraction :
    Tendsto (fun j : ℕ × ℕ => (j.1:ℝ)/j.2) nested (𝓝 0) :=
  twice (f := fun m n => (m:ℝ)/n) (g := fun _ => 0)
    (fun _ => tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) tendsto_const_nhds

theorem ignore_outer {E : Type*} [TopologicalSpace E] {f : ℕ → E} {x : E}
    (h : Tendsto (fun j : ℕ × ℕ => f j.2) nested (𝓝 x)) :
    Tendsto f atTop (𝓝 x) := by
  intro V hV
  obtain ⟨_,hh⟩ := (eventually_curry_iff.mp (h hV)).exists
  exact hh

theorem keep_close {u' v' : ℕ → ℂ}
    (hR : 1 ≤ R) (hJ : 16*R*out J < 1)
    (hh : ∀ᶠ j in nested,
      ‖driver j.2 (sample u j.2)‖ ≤ R/8 ∧ ‖driver j.2 (sample u' j.2)‖ ≤ R/8 ∧
      ‖endPoint u v j‖ ≤ R/8 ∧ ‖endPoint u' v' j‖ ≤ R/8)
    (ht : Tendsto (fun j => endPoint u v j - endPoint u' v' j) nested (𝓝 0)) :
    Tendsto (fun n => stage u v J n - stage u' v' J n) atTop (𝓝 0) := by
  have he := (ht.norm.add (late_fraction.mul_const R)).const_mul 2
  rw [norm_zero,zero_mul,zero_add,mul_zero] at he
  apply ignore_outer
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [hh,fixed_offset J R hJ] with j hj hm
  exact final_part hm.1 hm.2.1 hm.2.2.1 hR hm.2.2.2.1 hm.2.2.2.2
    hj.1 hj.2.1 hj.2.2.1 hj.2.2.2

theorem pair (hu : Tendsto u atTop (𝓝 t)) (hv : Tendsto v atTop (𝓝 w)) (hw : incoming w s) :
    ∃ J, Tendsto (fun n => stage u v J n - stage (fun _ => t+s) (fun _ => 0) J n)
      atTop (𝓝 0) := by
  let R := 8*(1+‖slope₀*(t-base)‖+‖slope₀*(t+s-base)‖+‖s+(t-base)‖)
  have he := transfer (tendsto_const_nhds (x := t+s))
    (tendsto_const_nhds (x := (0:ℂ))) origin
  rw [show (0:ℂ)+(t+s-base) = s+(t-base) by abel] at he
  have h₀ : Tendsto out atTop (𝓝 0) := slow_end (Ultrafilter.of_le _)
  have ha := h₀.const_mul (16*R)
  rw [mul_zero] at ha
  obtain ⟨J,hJ⟩ := (ha.eventually (gt_mem_nhds zero_lt_one)).exists
  have hr : 1 ≤ R ∧ ‖slope₀*(t-base)‖ < R/8 ∧ ‖slope₀*(t+s-base)‖ < R/8 ∧
      ‖s+(t-base)‖ < R/8 := by
    unfold R
    refine ⟨?_,?_,?_,?_⟩ <;> linarith [norm_nonneg (slope₀*(t-base)),
      norm_nonneg (slope₀*(t+s-base)),norm_nonneg (s+(t-base))]
  refine ⟨J,keep_close hr.1 hJ ?_ (matched hu hv hw)⟩
  filter_upwards [((driven hu).comp second_time).norm.eventually (gt_mem_nhds hr.2.1),
    ((driven (tendsto_const_nhds (x := t+s))).comp second_time).norm.eventually
      (gt_mem_nhds hr.2.2.1),
    (transfer hu hv hw).norm.eventually (gt_mem_nhds hr.2.2.2),
    he.norm.eventually (gt_mem_nhds hr.2.2.2)] with j h₁ h₂ h₃ h₄
  exact ⟨h₁.le,h₂.le,h₃.le,h₄.le⟩

end LeanLibrary.BasinTransit
