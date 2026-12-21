module

public import LeanLibrary.ComplexDynamics.MarkedCenter.Result

/-! Sharp interior displacement from the boundary derivative. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CenterContact

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.MovingPhase LeanLibrary.TransitTranslation
open LeanLibrary.AnalyticMotion LeanLibrary.PhaseAccuracy LeanLibrary.QuadraticShot

variable {J m : ℕ} {T : ℝ}

open LeanLibrary.CuspMirror LeanLibrary.MeridianArc LeanLibrary.TransitAlignment
open LeanLibrary.OrbitComparison LeanLibrary.HyperbolicComponents
open LeanLibrary.ExteriorLogarithm LeanLibrary.InouShishikura LeanLibrary.Tuning
open scoped ComplexConjugate

variable {L : Ultrafilter ℕ} {U : ℕ → ℂ}
open LeanLibrary.LiftedFamily

open LeanLibrary.RotationTree LeanLibrary.RationalAttachments LeanLibrary.SatelliteTower
open LeanLibrary.InnerMultiplier LeanLibrary.CardioidPortrait LeanLibrary.MirrorLine
open LeanLibrary.BlockFraction LeanLibrary.BoundaryExtension
variable {g : ℂ → ℂ} {B C : ℝ} {D : Set ℂ}
open LeanLibrary.RationalSatelliteChains

open LeanLibrary.MarkedCenter LeanLibrary.RotationSheets LeanLibrary.ReturnRecognition
open LeanLibrary.SatelliteTangency
variable {F H : ℂ → ℂ} {θ : ℚ} {p q : ℕ}

/-- The Schwarz estimate degenerates continuously when the real part
is merely nonnegative. -/
theorem harnack (hf : DifferentiableOn ℂ F disk) (hs : ∀ w ∈ disk, 0 ≤ (F w).re)
    (hu : ‖u‖ < 1) : (1-‖u‖)*‖F 0‖ ≤ (1+‖u‖)*‖F u‖ := by
  let f := fun w => F 0-F w
  have hh : ‖f u‖ ≤ ‖u‖ * ‖2*((F 0).re:ℂ)-f u‖ := by
    have hc : Continuous (fun r : ℝ => ‖u‖ * ‖2*(r:ℂ)-f u‖) := by fun_prop
    apply ge_of_tendsto (hc.continuousWithinAt (x := (F 0).re) (s := Ioi (F 0).re)).tendsto
    filter_upwards [self_mem_nhdsWithin] with r hr
    apply schwarz_halfplane (R := r) ((differentiableOn_const _).sub hf) (sub_self _) _ hu
    intro w hw
    rw [Pi.sub_apply,sub_re]
    exact lt_of_le_of_lt (sub_le_self _ (hs _ hw)) hr
  have he : 2*((F 0).re:ℂ)-f u = conj (F 0)+F u := by
    unfold f
    apply Complex.ext <;> simp <;> ring
  rw [he] at hh
  have hb := hh.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
  rw [Complex.norm_conj] at hb
  unfold f at hb
  linarith [norm_sub_norm_le (F 0) (F u)]

theorem center_bound (hf : DifferentiableOn ℂ F disk) (hs : ∀ w ∈ disk, 0 ≤ (F w).re)
    (hh : F 1 = 0) (hd : HasDerivWithinAt F a disk 1) : ‖F 0‖ ≤ 2*‖a‖ := by
  have ht : Tendsto (fun u : ℝ => (u:ℂ)) (𝓝[<] 1) (𝓝 1) := by
    simpa using (continuous_ofReal.continuousWithinAt (x := 1) (s := Iio 1)).tendsto
  have hs' : Tendsto (fun u : ℝ => (u:ℂ)) (𝓝[<] 1) (𝓝[disk \ {1}] (1:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
      with v hv hv'
    have h : ‖(v:ℂ)‖ < 1 := by rw [norm_real,Real.norm_eq_abs,abs_of_pos hv'];exact hv
    exact ⟨mem_ball_zero_iff.mpr h,fun he => h.ne (by rw [show (v:ℂ) = 1 from he,norm_one])⟩
  have hl := (hasDerivWithinAt_iff_tendsto_slope.mp hd).comp hs'
  apply ge_of_tendsto (hl.norm.const_mul 2)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
    with v hv hv'
  change v < 1 at hv
  have he : ‖(v:ℂ)‖ = v := by rw [norm_real,Real.norm_eq_abs,abs_of_pos hv']
  have hu := harnack hf hs (he.trans_lt hv)
  have hm := congrArg norm (sub_smul_slope F 1 (v:ℂ))
  rw [vsub_eq_sub,smul_eq_mul,norm_mul,hh,sub_zero,← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,
    abs_of_neg (sub_neg.mpr hv),ofReal_one,neg_sub] at hm
  rw [he,← hm] at hu
  change _ ≤ 2*‖slope F 1 v‖
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hv)
  apply hu.trans
  rw [← mul_assoc,mul_comm (1+v),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) (by linarith)

end LeanLibrary.CenterContact
