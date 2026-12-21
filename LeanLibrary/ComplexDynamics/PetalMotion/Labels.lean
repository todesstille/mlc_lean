module

public import LeanLibrary.ComplexDynamics.PetalExtension.Result
public import LeanLibrary.ComplexDynamics.MovingMark.Result

/-! Continuity of the parabolic labels under variations of the base map. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PetalMotion

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.NormalizedTransit
open LeanLibrary.PetalExtension LeanLibrary.MovingMark
open LeanLibrary.MarkedCut LeanLibrary.CriticalInverse LeanLibrary.ExteriorStep
open LeanLibrary.RegularOrbit LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {S T : Set ℂ} {H L E K : ℂ → ℂ → ℂ} {A v₀ : ℂ → ℂ} {p q : ℂ}
variable {G f g j Y X W Z U V : ℂ → ℂ} {z w a b t x y u v : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

/-- All estimates needed to follow a label of the parabolic chart. -/
structure Label (f Z : ℂ → ℂ) : Prop extends Reference f Z where
  shape : ∃ g j, Tilted f g ∧ Inverse g j ∧ Z = physical j

theorem labels (hf : f ∈ baseClass) : ∃ Z, Label f Z := by
  obtain ⟨g,j,hg,hj,_,hz⟩ := parabolic_strip hf
  exact ⟨_,⟨hz,fun _ => physical_safe hf hg hj⟩,g,j,hg,hj,rfl⟩

theorem Label.lipschitz (h : Label f Z) (hz : z ∈ target) (hw : w ∈ target) :
    ‖Z z - Z w‖ ≤ ‖z-w‖ := by
  obtain ⟨g,j,hg,hj,rfl⟩ := h.shape
  have ht := (physical_chord hg hj hz hw).2
  have he : 72 ≤ ‖j z‖ * ‖j w‖ := by
    nlinarith [sector_norm (hj.maps hz),sector_norm (hj.maps hw)]
  linarith [mul_le_mul_of_nonneg_left he (norm_nonneg (physical j z - physical j w))]

structure Base (H : ℂ → ℂ → ℂ) (S : Set ℂ) : Prop where
  domain : IsOpen S
  base : ∀ p ∈ S, H p ∈ baseClass
  joint : AnalyticOnNhd ℂ (uncurry H) (S ×ˢ ball 0 (1/2))

variable (h : Base H S)

include h in
theorem Base.samples (n : ℕ) : AnalyticOnNhd ℂ (fun p => post (H p) n) S := by
  induction n with
  | zero => exact fun _ _ => analyticAt_const
  | succ n ih =>
    intro p hp
    have hu : post (H p) n ∈ ball (0:ℂ) (1/2) :=
      mem_ball_zero_iff.mpr (by linarith [(post_upper (h.base p hp) n).2])
    simp only [critical_step]
    exact (h.joint _ ⟨hp,hu⟩).comp (analyticAt_id.prod (ih p hp))

include h in
theorem Base.interior (hl : ∀ p ∈ S, Label (H p) (L p)) (hp : p ∈ S)
    (hz : 1 < z.re) : ContinuousAt (fun q => L q z) p := by
  have hi : {z-1} ⊆ right := by
    rintro u (hu : u = z-1)
    change 0 < u.re
    rw [hu,sub_re,one_re];linarith
  refine Metric.continuousAt_iff'.mpr fun δ hd => ?_
  obtain ⟨M,ht⟩ := finite_test (isCompact_singleton) hi 1 hd
  have he : ∀ᶠ q in 𝓝 p, ∀ k ∈ Iic M,
      ‖post (H q) (k+2) - post (H p) (k+2)‖ ≤ 1 / ((M:ℝ)+1) := by
    rw [eventually_all_finite (finite_Iic M)]
    intro k _
    exact (Metric.continuousAt_iff'.mp ((h.samples (k+2)) p hp).continuousAt _
      (by positivity : 0 < 1 / ((M:ℝ)+1))).mono fun q hq => by simpa only [dist_eq_norm] using hq.le
  filter_upwards [h.domain.mem_nhds hp,he] with q hq he'
  let F := fun w => L q (1+w) - L p (1+w)
  have hw {w : ℂ} (hm : w ∈ slab (M+2)) : 1+w ∈ target := by
    change 1 ≤ (1+w).re
    rw [add_re,one_re];linarith [hm.1]
  have ha : AnalyticOnNhd ℂ F (slab (M+2)) := by
    intro w hm
    exact (((hl q hq).analytic _ (hw hm)).sub
      ((hl p hp).analytic _ (hw hm))).comp (f := fun z => 1+z) (analyticAt_const.add analyticAt_id)
  have hb (w) (hm : w ∈ slab (M+2)) : ‖F w‖ ≤ 1 := by
    exact (norm_sub_le _ _).trans (by
      linarith [((hl q hq).small _ (hw hm)).2,((hl p hp).small _ (hw hm)).2])
  have hc (k : ℕ) (hk : k ≤ M) : ‖F (k+2)‖ ≤ 1 / ((M:ℝ)+1) := by
    unfold F
    rw [← show ((k+2:ℕ):ℂ) = k+2 by push_cast;rfl,
      old_sample (hl q hq).toParametrization,old_sample (hl p hp).toParametrization]
    exact he' k hk
  simpa only [F,add_sub_cancel,dist_eq_norm] using ht F ha hb hc (z-1) rfl

include h in
theorem Base.continuous (hl : ∀ p ∈ S, Label (H p) (L p)) (hp : p ∈ S)
    (hz : z ∈ target) : ContinuousAt (fun q => L q z) p := by
  refine Metric.continuousAt_iff'.mpr fun δ hd => ?_
  let w := z + ↑(δ/4)
  have hw : 1 < w.re := by
    change 1 ≤ z.re at hz
    unfold w;rw [add_re,ofReal_re];linarith
  have hw' : w ∈ target := hw.le
  have hh : ‖w-z‖ = δ/4 := by
    rw [show w-z = ↑(δ/4) from add_sub_cancel_left _ _,norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  filter_upwards [h.domain.mem_nhds hp,Metric.continuousAt_iff'.mp
    (h.interior hl hp hw) (δ/2) (half_pos hd)] with q hq hm
  have hp' := (hl p hp).lipschitz hw' hz
  have hq' := (hl q hq).lipschitz hw' hz
  rw [dist_eq_norm] at hm ⊢
  rw [norm_sub_rev (L q w)] at hq'
  linarith [norm_sub_le_norm_sub_add_norm_sub (L q z) (L q w) (L p z),
    norm_sub_le_norm_sub_add_norm_sub (L q w) (L p w) (L p z)]

end LeanLibrary.PetalMotion
