module

public import LeanLibrary.ComplexDynamics.RealPassage.Result

/-! Synchronizing complex transit profiles on a real flight. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitOrigin

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

def first (a : ℂ) := dslope turn 0 a

def second (a : ℂ) := dslope first 0 a

theorem first_zero : first 0 = kappa := by rw [first,dslope_same,turn_jet.2.2.deriv]

theorem first_eq (a : ℂ) : a * first a = turn a - 1 := by
  simpa only [smul_eq_mul,sub_zero,turn_jet.2.1,first] using sub_smul_dslope turn 0 a

theorem second_eq (a : ℂ) : a * second a = first a - kappa := by
  simpa only [smul_eq_mul,sub_zero,first_zero,second] using sub_smul_dslope first 0 a

theorem first_analytic : AnalyticAt ℂ first 0 :=
  (turn_jet.1 0 (mem_univ _)).dslope 0

theorem second_zero : second 0 = kappa^2/2 := by
  have he (z : ℂ) (hz : z ≠ 0) : 4 * second (2*z) - 2*second z = (first z)^2 := by
    have hh : turn (2*z) = turn z ^ 2 := by
      rw [turn,turn,show kappa*(2*z) = kappa*z+kappa*z by ring,Complex.exp_add,pow_two]
    have hf : 2*first (2*z) = 2*first z + z*(first z)^2 := by
      apply mul_left_cancel₀ hz
      rw [← mul_assoc,mul_comm z (2:ℂ),first_eq]
      rw [hh]
      linear_combination -(z*first z + turn z + 1) * first_eq z
    apply mul_left_cancel₀ hz
    linear_combination 2 * second_eq (2*z) - 2 * second_eq z + hf
  have ha : ContinuousAt second 0 := (first_analytic.dslope 0).continuousAt
  have hb : Tendsto (fun z : ℂ => 2*z) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℂ)) (s := {0}ᶜ))).const_mul 2)
  have hc := ((ha.tendsto.comp hb).const_mul 4).sub
    ((ha.tendsto.mono_left nhdsWithin_le_nhds).const_mul 2)
  have hd := (first_analytic.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).pow 2
  have h := tendsto_nhds_unique hc (hd.congr'
    (Eventually.mono self_mem_nhdsWithin fun z hz => (he z hz).symm))
  rw [first_zero] at h
  linear_combination h/2

end LeanLibrary.TransitOrigin
