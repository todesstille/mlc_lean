module

public import LeanLibrary.ComplexDynamics.SecondPhaseCut.Lift

/-! SecondPhaseCut — Cross. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SecondPhaseCut


open Complex Function Set Filter Metric Topology
open LeanLibrary.OuterBridge LeanLibrary.HyperbolicComponents
open LeanLibrary.RotationTree LeanLibrary.ReturnAltitude LeanLibrary.RotationInverse
open LeanLibrary.BlockFraction LeanLibrary.LiftedFamily LeanLibrary.PrimaryCubicUpper
open LeanLibrary.ExternalEscape LeanLibrary.GreenContinuity LeanLibrary.ParameterHeight
open LeanLibrary.ParameterRays LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate
variable {q m n : ℕ} {u w v z e : ℂ} {B T : ℝ}

open LeanLibrary.SecondPhaseBand

def scaled (q m : ℕ) (e w : ℂ) := (q:ℝ)^3 * (m:ℝ)^2 * dist w (plane q (e/m))

theorem reach :
    ∃ B > (0:ℝ), ∃ N : ℕ, ∀ q ≥ N, ∀ m ≥ N, ∀ e : ℂ, (e = 1 ∨ e = -1) →
    ∀ v : ℂ, ‖v‖ = 1 → ∀ s t : ℝ, 0 < s → s ≤ t →
    ∀ L > (0:ℝ), scaled q m e (parameterRay v t) < L →
    84*(L+B) ≤ scaled q m e (parameterRay v s) →
    (∀ a ∈ Icc s t, scaled q m e (parameterRay v a) ≤ (m:ℝ)/2) →
    ∃ a ∈ Ico s t, ∃ z : ℂ, parameterRay v a = plane q (e/((m:ℂ)-z)) ∧
      (z.re = L ∨ z.re = -L) ∧ 0 < -(e.re*z.im) ∧ -(e.re*z.im) ≤ B := by
  obtain ⟨B,hB,N,hN⟩ := chart
  obtain ⟨K,hK⟩ := eventually_atTop.mp (MeridianArc.scale 1)
  refine ⟨B,hB,N+K+2,?_⟩
  intro q hq m hm e he v hv s t hs hst L hL hx hy h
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
  have hu : |(f t).re| < L :=
    (abs_re_le_norm _).trans_lt ((hf t (right_mem_Icc.mpr hst)).2.2.2.2.trans_lt hx)
  have ht := hf s (left_mem_Icc.mpr hst)
  have hi : |(f s).im| ≤ B := by
    have hh := ht.2.1
    have hj := ht.2.2.1
    rcases he with rfl|rfl <;> simp at hh hj <;> rw [abs_le] <;> constructor <;> linarith
  have hd : L ≤ |(f s).re| := by
    unfold scaled at hy
    linarith [ht.2.2.2.1,norm_le_abs_re_add_abs_im (f s)]
  obtain ⟨a,ha,ha'⟩ := isPreconnected_Icc.intermediate_value
    (right_mem_Icc.mpr hst) (left_mem_Icc.mpr hst)
    (continuous_re.comp_continuousOn hc).abs (show L ∈ Icc _ _ from ⟨hu.le,hd⟩)
  have ha'' : |(f a).re| = L := ha'
  refine ⟨a,⟨ha.1,ha.2.lt_of_ne ?_⟩,f a,(hf a ha).1,(abs_eq hL.le).mp ha'',
    (hf a ha).2.1,(hf a ha).2.2.1⟩
  rintro rfl
  exact hu.ne ha''

end LeanLibrary.SecondPhaseCut
