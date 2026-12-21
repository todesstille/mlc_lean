module

public import LeanLibrary.ComplexDynamics.CuspSeparation.Result

/-! Holomorphic motion of a ray above the critical level. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RightAccess

open Complex Function Set Filter Metric Topology
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase

variable {E : Type*} [TopologicalSpace E] {S : Set E} {x : E} {f g : E → ℂ}
variable {c z w u : ℂ} {n q m : ℕ} {a b h r : ℝ} {γ : ℝ → ℂ}


open LeanLibrary.LeftRay LeanLibrary.RealPassage LeanLibrary.TransitGreen LeanLibrary.TransitOrigin LeanLibrary.FlightVariation
open LeanLibrary.ParameterRoots LeanLibrary.CuspInterior

theorem analytic_ray (hu : ‖u‖ = 1) (ha : potential c 0 < a) :
    AnalyticAt ℂ (fun d => upperRay d u a) c := by
  obtain ⟨T,hT⟩ := height_choice (Bornology.isBounded_singleton (x := c))
  have hz : 0 ≤ potential c 0 := Polynomial.dynamicalGreen_nonneg (by simp) _
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (T/a) (show (1:ℝ) < 2 by norm_num)
  replace hn := (div_lt_iff₀ (hz.trans_lt ha)).mp hn
  induction n generalizing a u with
  | zero =>
    rw [pow_zero, one_mul] at hn
    exact (starts_high hT (mem_singleton c) hu hn).2
  | succ n ih =>
    have he : potential c 0 < 2*a := by linarith
    have hu₂ : ‖u^2‖ = 1 := by rw [norm_pow,hu,one_pow]
    rw [pow_succ,mul_assoc] at hn
    have hi := ih hu₂ he hn
    have hc : Continuous (fun d : ℂ => (d,a)) := continuous_id.prodMk continuous_const
    have ht := (joint_upper hu (c,a) ha).comp (f := fun d : ℂ => (d,a)) (x := c) hc.continuousAt
    refine SheetDescent.lift_analytic (g := fun d => upperRay d u a) ht
      (upper_nonzero hu ha) ?_
    have hp := continuous_green_pair.comp' (show Continuous (fun d : ℂ => (d,(0:ℂ))) from continuous_id.prodMk continuous_const)
    have hev : ∀ᶠ d in 𝓝 c, potential d 0 < a :=
      (hp.continuousAt (x := c)).eventually (gt_mem_nhds ha)
    apply (hi.sub analyticAt_id).congr
    filter_upwards [hev] with d hd
    change upperRay d (u^2) (2*a) - d = upperRay d u a ^ 2
    rw [← upper_step hu hd]
    simp [quadraticMap, pow_two]

end LeanLibrary.RightAccess
