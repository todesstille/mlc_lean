module

public import LeanLibrary.ComplexDynamics.TunedParentChoice.Result

/-! A whole interval of second phases on one and the same tuned ray. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SecondCrossingStrip

open Complex Function Set Filter Metric Topology
open LeanLibrary.OuterBridge LeanLibrary.HyperbolicComponents
open LeanLibrary.ExternalEscape LeanLibrary.GreenContinuity LeanLibrary.ParameterHeight
open LeanLibrary.ParameterRays LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate
open LeanLibrary.SecondPhaseCut LeanLibrary.SecondAccessCap LeanLibrary.TunedParentChoice
open LeanLibrary.SecondPhysicalWindow LeanLibrary.SecondPhaseBand
open LeanLibrary.Tuning LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake
open LeanLibrary.PeriodicDirections LeanLibrary.SharpSecondCap LeanLibrary.DynamicalRays
open scoped ComplexConjugate
open LeanLibrary.Tuning.Root LeanLibrary.ClosedWake LeanLibrary.PeriodicParameterPair
variable {q m n p A : ℕ} {u w v z e : ℂ} {B C H ε x σ r t : ℝ}

/-- The exit and all intermediate vertical sections can be taken
on the same side, with a single continuous choice of phase. -/
theorem traverse :
    ∃ B > (0:ℝ), ∃ N : ℕ, ∀ q ≥ N, ∀ m ≥ N, ∀ e : ℂ, (e = 1 ∨ e = -1) →
    ∀ v : ℂ, ‖v‖ = 1 → ∀ s t : ℝ, 0 < s → s ≤ t →
    ∀ C L : ℝ, 0 < C → C ≤ L → scaled q m e (parameterRay v t) < C →
    84*(L+B) ≤ scaled q m e (parameterRay v s) →
    (∀ a ∈ Icc s t, scaled q m e (parameterRay v a) ≤ (m:ℝ)/2) →
    ∃ b : ℝ, (b = 1 ∨ b = -1) ∧ ∃ f : ℝ → ℂ, ContinuousOn f (Icc s t) ∧
      (∀ a ∈ Icc s t, parameterRay v a = point q m e (f a) ∧
        0 < -(e.re*(f a).im) ∧ -(e.re*(f a).im) ≤ B) ∧
      ∀ y ∈ Icc C L, ∃ a ∈ Ico s t, (f a).re = b*y := by
  obtain ⟨B,hB,N,hN⟩ := chart
  obtain ⟨K,hK⟩ := eventually_atTop.mp (MeridianArc.scale 1)
  refine ⟨B,hB,N+K+2,?_⟩
  intro q hq m hm e he v hv s t hs hst C L hC hL hx hy h
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
  have he' : ‖e‖ = 1 := by rcases he with rfl|rfl <;> simp
  have hz (a : ℝ) (ha : a ∈ Icc s t) := hN q (by omega) m (by omega) e he (parameterRay v a)
    (by intro hp;have h' := (height_membership _).mpr hp
        rw [parameter_ray_height hv (hs.trans_le ha.1)] at h'
        linarith [ha.1])
    ((h a ha).trans (by linarith))
  choose! f hf using hz
  have hf' (a : ℝ) (ha : a ∈ Icc s t) :
      parameterRay v a = plane q (e/((m:ℂ)-f a)) ∧ ‖f a‖ ≤ (m:ℝ)/2 :=
    ⟨(hf a ha).1,(hf a ha).2.2.2.2.trans (h a ha)⟩
  have hc := lift_continuous (q := q) (S := Icc s t) (by omega) hm' he'
    (fun u w hu hw => (hK q (by omega) u w hu hw).1)
    ((parameter_ray_continuous hv).mono (fun a ha => hs.trans_le ha.1)) hf'
  have hu : |(f t).re| < C :=
    (abs_re_le_norm _).trans_lt ((hf t (right_mem_Icc.mpr hst)).2.2.2.2.trans_lt hx)
  have ht := hf s (left_mem_Icc.mpr hst)
  have hi : |(f s).im| ≤ B := by
    have hh := ht.2.1
    have hj := ht.2.2.1
    rcases he with rfl|rfl <;> simp at hh hj <;> rw [abs_le] <;> constructor <;> linarith
  have hd : L ≤ |(f s).re| := by
    unfold scaled at hy
    linarith [ht.2.2.2.1,norm_le_abs_re_add_abs_im (f s)]
  obtain ⟨b,hb,hb'⟩ : ∃ b : ℝ, (b = 1 ∨ b = -1) ∧ L ≤ b*(f s).re := by
    rcases le_total 0 (f s).re with hp|hp
    · exact ⟨1,Or.inl rfl,by rw [one_mul];rwa [abs_of_nonneg hp] at hd⟩
    exact ⟨-1,Or.inr rfl,by rw [neg_one_mul];rwa [abs_of_nonpos hp] at hd⟩
  refine ⟨b,hb,f,hc,fun a ha => ⟨(hf a ha).1,(hf a ha).2.1,(hf a ha).2.2.1⟩,?_⟩
  intro y hy
  have ht' : b*(f t).re < y := by
    rcases hb with rfl|rfl <;> linarith [hy.1,(abs_lt.mp hu).1,(abs_lt.mp hu).2]
  obtain ⟨a,ha,ha'⟩ := isPreconnected_Icc.intermediate_value
    (right_mem_Icc.mpr hst) (left_mem_Icc.mpr hst)
    (continuousOn_const.mul (continuous_re.comp_continuousOn hc))
    (show y ∈ Icc (b*(f t).re) (b*(f s).re) from ⟨ht'.le,hy.2.trans hb'⟩)
  have heq : b*(f a).re = y := ha'
  refine ⟨a,⟨ha.1,ha.2.lt_of_ne (by rintro rfl;linarith)⟩,?_⟩
  rcases hb with rfl|rfl <;> linarith

end LeanLibrary.SecondCrossingStrip
