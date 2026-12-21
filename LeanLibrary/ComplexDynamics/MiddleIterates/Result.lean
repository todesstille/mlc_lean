module

public import LeanLibrary.ComplexDynamics.MiddleIterates.Real

/-! MiddleIterates — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MiddleIterates

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior LeanLibrary.LeftRay
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport

open LeanLibrary.JointTransit LeanLibrary.IncomingBasin LeanLibrary.BasinTransit
open LeanLibrary.RealPassage LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit
open LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion
variable {d r : ℕ → ℕ} {u v : ℕ → ℂ} {w t s z : ℂ} {j : ℕ}

theorem drive (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun i => driver (d i) (plane (d i) (u i))) atTop (𝓝 (slope₀*(t-base))) := by
  have ha := JointTransit.joint (p := t) (f := fun n u => driver n (plane n u))
    (q := slope₀*(t-base)) (fun v h => by simpa only [sample] using driven h)
  have he := ha.comp (hd.prodMk hu)
  simp only [Function.comp_def] at he
  exact he

theorem index (hd : Tendsto d atTop atTop)
    (hr : Tendsto r atTop atTop) (hs : Tendsto (fun i => d i + 1 - r i) atTop atTop)
    (R : ℝ) :
    ∀ᶠ j in nested, 0 < d j.2 ∧ j.1 ≤ r j.2 ∧ r j.2 ≤ d j.2+1 ∧
      -(1:ℝ)/4 ≤ flight (d j.2) j.1 ∧
      16*R*(flight (d j.2) (r j.2)-flight (d j.2) j.1) ≤ 1 := by
  have hl := early_zero.comp (reindex hd)
  have ht := (((middle_zero hd hr hs).comp second_time).sub hl).const_mul (16*R)
  rw [sub_zero,mul_zero] at ht
  have h₃ : ∀ᶠ j in nested, j.1 ≤ r j.2 :=
    eventually_curry_iff.mpr (Eventually.of_forall fun m => hr.eventually (eventually_ge_atTop m))
  filter_upwards [h₃,(hd.comp second_time).eventually (eventually_gt_atTop 0),
    (hs.comp second_time).eventually (eventually_gt_atTop 0),
    hl.eventually (lt_mem_nhds (by norm_num : -(1:ℝ)/4 < 0)),
    ht.eventually (gt_mem_nhds one_pos)] with j h₃' hn hi hx ht'
  change 0 < d j.2 + 1 - r j.2 at hi
  exact ⟨hn,h₃',(Nat.sub_pos_iff_lt.mp hi).le,hx.le,ht'.le⟩

theorem guarded (hd : Tendsto d atTop atTop)
    (hr : Tendsto r atTop atTop) (hs : Tendsto (fun i => d i + 1 - r i) atTop atTop)
    (hu : Tendsto u atTop (𝓝 t)) (hv : Tendsto v atTop (𝓝 w)) (hw : incoming w s) :
    ∃ R : ℝ, ∀ᶠ i in atTop, ‖change (d i) (plane (d i) (u i)) (v i) (r i)‖ ≤ R := by
  let R := 8*(‖s‖+‖slope₀*(t-base)‖+1)
  have he := entry_change hd hu hv hw
  have hh := drive hd hu
  have h₁ := (hh.comp second_time).norm.eventually (gt_mem_nhds
    (show ‖slope₀*(t-base)‖ < R/8 by unfold R;linarith [norm_nonneg s]))
  have h₂ := he.norm.eventually (gt_mem_nhds
    (show ‖s‖ < R/8 by unfold R;linarith [norm_nonneg (slope₀*(t-base))]))
  have hR : 1 ≤ R := by unfold R;linarith [norm_nonneg s,norm_nonneg (slope₀*(t-base))]
  obtain ⟨_,hg⟩ := (eventually_curry_iff.mp ((index hd hr hs R).and (h₁.and h₂))).exists
  refine ⟨R,?_⟩
  filter_upwards [hg] with i hi
  obtain ⟨⟨hn,hij,hj,hx,hb⟩,hc,hw'⟩ := hi
  exact (controlled hn hij hj hx hR hb hc.le hw'.le).1

/-- For any starting point in the incoming basin, every iterate at a
diverging distance from both ends of a transit converges to the cusp. -/
theorem midpoint (hd : Tendsto d atTop atTop)
    (hr : Tendsto r atTop atTop) (hs : Tendsto (fun i => d i + 1 - r i) atTop atTop)
    (hu : Tendsto u atTop (𝓝 t)) (hv : Tendsto v atTop (𝓝 w)) (hw : w ∈ basin) :
    Tendsto (fun i => (quadraticMap (plane (d i) (u i)))^[r i] (v i)) atTop (𝓝 (1/2)) := by
  obtain ⟨R,hR⟩ := guarded hd hr hs hu hv (represents hw)
  have hg := (mid_drift hd hr hs).norm.mul_const R
  rw [norm_zero,zero_mul] at hg
  have he : Tendsto (fun i => (drift (d i) (r i):ℂ) *
      change (d i) (plane (d i) (u i)) (v i) (r i)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
    filter_upwards [hR] with i hi
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)
  have hh := ((continuous_ofReal.continuousAt.tendsto.comp
    (middle_zero hd hr hs)).const_add (1/2)).add he
  rw [ofReal_zero,add_zero,add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hd.eventually (eventually_gt_atTop 0)] with i hi
  exact (recover hi _ _ _).symm

end LeanLibrary.MiddleIterates
