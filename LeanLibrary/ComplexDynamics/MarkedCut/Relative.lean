module

public import LeanLibrary.ComplexDynamics.MarkedCut.Oscillation

/-! A uniform comparison relative to the distance from the marked critical value. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedCut

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.NormalizedTransit
open LeanLibrary.CriticalInverse LeanLibrary.ExteriorStep
open LeanLibrary.RegularOrbit LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {f g j h Y X W Z U V : ℂ → ℂ} {z w a b t x y u v : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

theorem one_band (hb : 1 ≤ B) : (1:ℂ) ∈ band B :=
  ⟨LeanLibrary.AttractingSector.one_mem,by simpa using hb⟩

theorem relative_error (hf : f ∈ baseClass) (hg : Tilted f g) (hj : Inverse g j)
    (hB : 3 ≤ B) (hU : Normalized f a B U) (ha : ‖turn a-1‖ < allowance)
    (he : ε ≤ allowance) (hc : ∀ z ∈ band B, ‖U z-physical j z‖ < ε)
    (hw : w ∈ band B) (hu : w.re ≤ 2) :
    ‖U w-physical j w‖ ≤
      50*(1200*ε + 300000*‖turn a-1‖) * ‖physical j w-criticalValue‖ := by
  let Z := physical j
  let F := twist f (turn a)
  have hz : Parametrization f Z := physical_param hf hg hj
  have hh : F (U w) = U (w+1) := (hU.abel _ hw _ (shifted_band hB hw hu)).mpr rfl
  have hk : F criticalValue = U 2 := by
    rw [← hU.mark]
    exact (hU.abel _ (one_band hU.width) _ (two_band hB)).mpr (by norm_num)
  have hv : f criticalValue = Z 2 := by
    rw [← hz.marked,hz.add _ LeanLibrary.AttractingSector.one_mem,one_add_one_eq_two]
  have hid : F (U w)-F (Z w) = ((U (w+1)-Z (w+1))-(U 2-Z 2)) -
      ((F (Z w)-f (Z w))-(F criticalValue-f criticalValue)) := by
    rw [hh,hk,hv,hz.add _ hw.1];ring
  have h1 := chart_error hB hU hz hc hw hu
  have h2 := angle_error hf ha (hz.small _ hw.1).2
    (show ‖criticalValue‖ < 0.172 by rw [← hz.marked];exact (hz.small _ (one_band hU.width).1).2)
  have h3 := physical_safe hf hg hj hw.1
  have hp := (norm_nonneg _).trans_lt (hc _ hw)
  have h0 : ‖Z w - physical j w‖ < allowance := by
    unfold Z;rw [sub_self,norm_zero];exact allowance_pos
  have h4 := local_separation hf h3 ha ((hc _ hw).trans_le he) h0
  change ‖U w-physical j w‖ ≤ 50 * ‖F (U w)-F (Z w)‖ at h4
  rw [hid] at h4
  have h5 := mul_le_mul_of_nonneg_left (critical_spacing hg hj hw.1)
    (by positivity : 0 ≤ 8*ε)
  apply h4.trans
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num : (0:ℝ) ≤ 50)).trans
  unfold Z F at *
  linarith

theorem slit_band (hf : f ∈ baseClass) (hg : Tilted f g) (hj : Inverse g j)
    (hB : 3 ≤ B) (hU : Normalized f a B U) (ha : ‖turn a-1‖ < allowance)
    (hc : ∀ z ∈ band B, ‖U z-physical j z‖ < allowance)
    (hw : w ∈ band B) (hu : w.re ≤ 2) (hn : w ≠ 1) :
    U w ∈ CriticalInverse.window := by
  refine ⟨cut_of_relative hg hj hw.1 hn ?_,mem_ball_zero_iff.mpr ?_⟩
  · have hh := relative_error hf hg hj hB hU ha le_rfl hc hw hu
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    unfold allowance rad at ha ⊢
    linarith
  · have hh := hc w hw
    unfold allowance rad at hh
    linarith [norm_le_norm_sub_add (U w) (physical j w),(physical_bound hj hw.1).2]

end LeanLibrary.MarkedCut
