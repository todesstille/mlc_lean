module

public import LeanLibrary.ComplexDynamics.TransitGreen.Limit

/-! TransitGreen — Envelope. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitGreen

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

def envelope (z : ℂ) := (2:ℝ)^(-z.re) * green z

theorem continuous_envelope : Continuous envelope :=
  ((Real.continuous_const_rpow (by norm_num : (2:ℝ) ≠ 0)).comp
    continuous_re.neg).mul continuous_green

theorem periodic : Periodic envelope 1 := by
  intro z
  rw [envelope,envelope,positive_shift,add_re,one_re,neg_add,
    Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_neg_one]
  ring

theorem envelope_limit :
    TendstoLocallyUniformly (fun n : ℕ => fun z : ℂ =>
      (2:ℝ)^((n:ℝ)-z.re)*parameterHeight (plane n z)) envelope atTop := by
  refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun z => ?_
  have hd : Tendsto (@Prod.fst ℕ ℂ) (atTop ×ˢ 𝓝 z) atTop := tendsto_fst
  have hu : Tendsto (@Prod.snd ℕ ℂ) (atTop ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
  have hm := (((Real.continuous_const_rpow (by norm_num : (2:ℝ) ≠ 0)).comp
    continuous_re.neg).continuousAt.tendsto.comp hu).mul (moving_green hd hu)
  refine ((continuous_envelope.continuousAt.tendsto.comp hu).prodMk_nhds
    (hm.congr ?_)).mono_right (nhds_le_uniformity _)
  rintro ⟨n,t⟩
  change (2:ℝ)^(-t.re) * scaled n t = 2^((n:ℝ)-t.re)*parameterHeight (plane n t)
  rw [scaled,sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_natCast]
  ring

/-- Uniform asymptotic on any bounded band of reciprocal imaginary parts. -/
theorem band (B : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ a : ℂ, (N:ℝ) ≤ a⁻¹.re → |a⁻¹.im| ≤ B →
      |(2:ℝ)^a⁻¹.re * parameterHeight (param a) - envelope (-a⁻¹)| < ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (tendstoLocallyUniformly_iff_forall_isCompact.mp envelope_limit _
      (isCompact_closedBall (0:ℂ) (B+1))) ε hε)
  refine ⟨N,?_⟩
  intro a ha hb
  let n := ⌊a⁻¹.re⌋₊
  let t := (n:ℂ) - a⁻¹
  have hn : N ≤ n := Nat.le_floor ha
  have h₁ : (n:ℝ) ≤ a⁻¹.re := Nat.floor_le ((Nat.cast_nonneg N).trans ha)
  have h₂ : a⁻¹.re < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hu : t ∈ closedBall (0:ℂ) (B+1) := by
    refine mem_closedBall_zero_iff.mpr ((norm_le_abs_re_add_abs_im _).trans ?_)
    have hx : |(n:ℝ)-a⁻¹.re| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    simp only [t,sub_re,sub_im,natCast_re,natCast_im,zero_sub,abs_neg]
    linarith
  have hf : envelope t = envelope (-a⁻¹) := by
    simpa [t,sub_eq_neg_add] using periodic.nat_mul n (-a⁻¹)
  have h := hN n hn t hu
  have ht : (n:ℝ)-t.re = a⁻¹.re := by simp [t]
  have hc : plane n t = param a := by simp [plane,t,angle]
  rw [dist_comm,Real.dist_eq,hf,ht,hc] at h
  exact h

end LeanLibrary.TransitGreen
