module

public import LeanLibrary.ComplexDynamics.ReturnUniformization.Period

/-! ReturnUniformization — Section. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturnUniformization

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport
local notation "J" => unitInterval
local notation "K" => filled (1/4)

open LeanLibrary.RayCutTest LeanLibrary.CriticalSymmetry

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LavaursCapture LeanLibrary.BasinTransit
local notation "Q" => quadraticMap (1/4)

open LeanLibrary.TransitWindow LeanLibrary.HighPotential LeanLibrary.JuliaLevels
variable {c e z x w t : ℂ} {n k m j : ℕ} {a b r h : ℝ} {F : ℂ → ℂ}
variable {d : ℕ → ℕ} {u v θ : ℕ → ℂ}

open LeanLibrary.BottcherWindow

open LeanLibrary.PathLimits
variable {P : ℕ → J → ℂ} {S : Set ℂ}

open LeanLibrary.ExitAngle

open LeanLibrary.FirstExitChart

variable {D : Set ℂ} {y : ℂ} {R : ℝ} {G : ℂ → ℂ}

theorem local_inj (he : ‖e‖ = 1) (hh : 0 ≤ h) (hw : w ∈ half) :
    ∃ V ∈ 𝓝 w, InjOn (output e h) V := by
  refine ⟨half ∩ ball w 1,inter_mem (half_open.mem_nhds hw) (ball_mem_nhds _ one_pos),?_⟩
  have hp (z) (hz : z ∈ half ∩ ball w 1) :
      -Real.pi < (-(z-w)).im ∧ (-(z-w)).im ≤ Real.pi := by
    have hh' : |(-(z-w)).im| < Real.pi := by
      rw [neg_im,abs_neg]
      have h := mem_ball.mp hz.2
      rw [dist_eq_norm] at h
      exact ((abs_im_le_norm _).trans_lt h).trans (by linarith [Real.pi_gt_three])
    exact ⟨(abs_lt.mp hh').1,(abs_lt.mp hh').2.le⟩
  have hq (z : ℂ) (hz : z ∈ half) : (h:ℂ)+z ∈ half := by
    change 0 < ((h:ℂ)+z).re
    rw [add_re,ofReal_re]
    exact add_pos_of_nonneg_of_pos hh hz
  intro x hx y hy hxy
  have ha := (high_bijection _).injOn (punctured he one_pos (hq x hx.1))
    (punctured he one_pos (hq y hy.1)) hxy
  simp only [input,ofReal_one,div_one] at ha
  have hb := mul_left_cancel₀ (norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)) ha
  have hc : Complex.exp (-(x-w)) = Complex.exp (-(y-w)) := by
    have hd (z : ℂ) : -(z-w) = -((h:ℂ)+z) + ((h:ℂ)+w) := by ring
    rw [hd x,hd y,Complex.exp_add _ ((h:ℂ)+w),Complex.exp_add _ ((h:ℂ)+w),hb]
  exact sub_left_inj.mp (neg_injective (Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (hp x hx).1 (hp x hx).2 (hp y hy).1 (hp y hy).2 hc))

theorem section_at (he : ‖e‖ = 1) (hh : 0 ≤ h)
    (hg : AnalyticAt ℂ G x) (hx : h < potential (1/4) (G x)) :
    ∃ r > (0:ℝ), ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball x r) ∧ MapsTo g (ball x r) half ∧
      ∀ y ∈ ball x r, output e h (g y) = G y := by
  obtain ⟨z,hz,hv⟩ := reaches (e := e) he hh hx
  have ho := output_analytic he hh z hz
  have hd := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ho).mp (local_inj he hh hz)
  let A := ho.hasStrictDerivAt.localInverse _ _ _ hd
  have ha : AnalyticAt ℂ A (G x) := hv ▸ ho.analyticAt_localInverse hd
  have he' : A (G x) = z := by
    rw [← hv]; exact (ho.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
  have hb : ∀ᶠ u in 𝓝 (G x), output e h (A u) = u := by
    rw [← hv]; exact ho.hasStrictDerivAt.eventually_right_inverse hd
  have hc := ha.comp hg
  have hm : ∀ᶠ y in 𝓝 x, (A ∘ G) y ∈ half :=
    hc.continuousAt.eventually (half_open.mem_nhds (by rw [comp_apply,he'];exact hz))
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp
    (hc.eventually_analyticAt.and (hm.and (hg.continuousAt.eventually hb)))
  exact ⟨r,hr,A ∘ G,fun _ h => (ht h).1,fun _ h => (ht h).2.1,fun _ h => (ht h).2.2⟩

end LeanLibrary.ReturnUniformization
