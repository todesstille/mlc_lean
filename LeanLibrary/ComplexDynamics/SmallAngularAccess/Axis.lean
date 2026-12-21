module

public import LeanLibrary.ComplexDynamics.MiddleIterates.Result

/-! Right access at heights large compared to the transit scale. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SmallAngularAccess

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

open LeanLibrary.MiddleIterates LeanLibrary.TransitWindow LeanLibrary.BottcherWindow LeanLibrary.HighPotential LeanLibrary.JuliaPassage

variable {d : ℕ → ℕ} {u : ℕ → ℂ} {ρ α : ℕ → ℝ} {t : ℂ}

theorem positive {n : ℕ} {a : ℝ} (hn : 0 < parameterHeight (reference n))
    (ha : parameterHeight (reference n) ≤ a) : 0 < (upperRay (reference n) 1 a).re := by
  have hh : potential (reference n) 0 < parameterHeight (reference n) := by
    linarith [(critical_height (reference n)).1]
  have h₀ : upperRay (reference n) 1 (parameterHeight (reference n)) = reference n := by
    simpa [start] using real_start 0 hn
  have hr : 0 < (reference n).re := by
    simp [reference,pow_two]
    nlinarith [sq_nonneg (speed n)]
  by_contra! h
  have hc := continuous_re.comp_continuousOn
    ((upper_tail_continuous (norm_one (α := ℂ)) hh).mono (show Icc (parameterHeight (reference n)) a ⊆ _ from Icc_subset_Ici_self))
  obtain ⟨s,hs,hz⟩ := intermediate_value_Icc' ha hc (show (0:ℝ) ∈ _ from
    ⟨h,by simpa only [comp_apply,h₀] using hr.le⟩)
  exact upper_nonzero (norm_one (α := ℂ)) (hh.trans_le hs.1)
    (Complex.ext hz (real_ray (by simp [reference,pow_two]) (hh.trans_le hs.1)))

theorem above (hd : Tendsto d atTop atTop)
    (hl : Tendsto (fun i => (2:ℝ)^(d i+1) * ρ i) atTop atTop) (j : ℕ) :
    ∀ᶠ i in atTop, start j (d i) ≤ ρ i := by
  have h := (real_limit.comp hd).const_mul ((2:ℝ)^(j+1))
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one _)),hl.eventually (eventually_ge_atTop ((2:ℝ)^(j+1)*TransitGreen.green base + 1))] with i hi hh
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^(d i+1) by positivity)
  unfold start
  simp only [comp_apply,pow_succ] at hi hh ⊢
  linarith

theorem excluded (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (ha : Tendsto ρ atTop (𝓝 0))
    (hl : Tendsto (fun i => (2:ℝ)^(d i+1) * ρ i) atTop atTop)
    (hw : Tendsto (fun i => upperRay (plane (d i) (u i)) 1 (ρ i))
      atTop (𝓝 (-(1/2:ℂ)))) : False := by
  let B := max ‖base‖ ‖t‖ + 1
  obtain ⟨j,hj⟩ := cutoff B
  have hf : ∀ᶠ i in atTop, free B (d i) (ρ i) := by
    filter_upwards [hd.eventually hj,above hd hl j] with i hi h
    exact fun s hs => (hi s hs).trans_le h
  have hm := JuliaPassage.flip (show (1/2:ℂ) ∈ frontier (filled (1/4)) from
    ⟨subset_closure LeanLibrary.CompactRayArc.cusp_in_filled,not_inside⟩)
  obtain ⟨_,s,hs,hh⟩ := RightAccess.compare hd ha hf hu
    (by unfold B; linarith [le_max_right ‖base‖ ‖t‖])
    (by unfold B; linarith [le_max_left ‖base‖ ‖t‖]) hw hm
  have hx := (continuous_re.continuousAt.tendsto.comp hh).eventually
    (gt_mem_nhds (show (-(1/2:ℂ)).re < 0 by norm_num))
  obtain ⟨i,hi,h₁,h₂⟩ := (hx.and (hs.tendsto_atTop.eventually
    ((hd.eventually real_positive).and (above hd hl 0)))).exists
  exact (positive h₁ (by simpa [start] using h₂)).not_ge hi.le

end LeanLibrary.SmallAngularAccess
