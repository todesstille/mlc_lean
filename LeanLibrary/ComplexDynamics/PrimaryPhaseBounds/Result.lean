module

public import LeanLibrary.ComplexDynamics.PrimaryPhaseBounds.Times

/-! PrimaryPhaseBounds — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrimaryPhaseBounds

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

open LeanLibrary.SmallAngularAccess LeanLibrary.LavaursCapture LeanLibrary.ExitAngle LeanLibrary.FirstExitChart

variable {q l : ℕ → ℕ} {m : ℕ}

open LeanLibrary.TransitFlip LeanLibrary.CuspChart LeanLibrary.JuliaLevels LeanLibrary.PathLimits LeanLibrary.LavaursBoundary

open LeanLibrary.PhaseTargets LeanLibrary.CuspMirror LeanLibrary.MirrorLine
open LeanLibrary.LogarithmicRotation LeanLibrary.PrimaryExitLimit
open LeanLibrary.HyperbolicComponents
open scoped ComplexConjugate
variable {B a : ℝ} {D p n : ℕ}
open LeanLibrary.CriticalShot LeanLibrary.LiftedFamily

theorem exclude (D m : ℕ) (up : Bool) :
    ∀ᶠ L : ℕ in atTop, ∀ p : ℕ, (D+3)*L+1 ≤ p →
      ∀ a ∈ Icc ((2:ℝ)^(p*D))⁻¹ (1/4^p), ∀ z : ℂ, ‖z‖ ≤ 21 →
      plane (time up p L) z ≠ parameterRay (labelAt p m) a := by
  by_contra hf
  rw [eventually_atTop] at hf
  push Not at hf
  choose L hL Q hQ b hb x hx he using hf
  obtain ⟨t,_,s,hs,hu⟩ := (isCompact_closedBall (0:ℂ) 21).tendsto_subseq
    (x := x) (fun i => mem_closedBall_zero_iff.mpr (hx i))
  have hl := (tendsto_atTop_mono hL tendsto_id).comp hs.tendsto_atTop
  let d i := time up (Q (s i)) (L (s i))
  have hq : Tendsto (Q ∘ s) atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) hl
    have := hQ (s i)
    simp only [comp_apply]
    have := Nat.le_mul_of_pos_left (L (s i)) (show 0 < D+3 by omega)
    omega
  have hd : Tendsto d atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [hl.eventually (eventually_ge_atTop (k+1))] with i hi
    have ht : L (s i) ≤ d i+1 := (times up (hQ (s i))).2.1
    simp only [comp_apply] at hi
    omega
  have hp (i : ℕ) : 0 < b i := lt_of_lt_of_le (by positivity) (hb i).1
  apply impossible (ρ := b ∘ s) hd hu hq (shifted up hl (fun i => hQ (s i)) m)
  · have hh := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hl
      ).inv_tendsto_atTop
    refine squeeze_zero (fun i => mul_nonneg (pos_factor _ _).le (hp _).le) ?_ hh
    intro i
    simpa only [Pi.inv_apply,one_div,Function.comp_apply,d] using (bound up (hQ (s i)) (hb (s i))).2
  · exact Eventually.of_forall fun i =>
      ⟨hp _,he _,(bound up (hQ (s i)) (hb (s i))).1⟩

theorem sphere_free (D m : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ᶠ p : ℕ in atTop,
      ∀ a ∈ Icc ((2:ℝ)^(p*D))⁻¹ (1/4^p),
      ∀ z : ℂ, ‖z‖ = L → plane p z ≠ parameterRay (labelAt p m) a := by
  filter_upwards [exclude D m true,exclude D m false] with L ht hf
  filter_upwards [eventually_ge_atTop ((D+3)*L+1),reflection_strip L] with p hp hs
  intro a ha z hz he
  have hb : plane p z ∉ mandelbrotSet := by
    have hh := parameter_ray_height (show ‖labelAt p m‖ = 1 from direction_norm _)
      (show 0 < a from lt_of_lt_of_le (by positivity) ha.1)
    rw [← he] at hh
    intro hc
    exact (show 0 < a from lt_of_lt_of_le (by positivity) ha.1).ne'
      (hh.symm.trans ((height_membership _).mpr hc))
  have hl : L < p := by
    have := Nat.le_mul_of_pos_left L (show 0 < D+3 by omega)
    omega
  rcases sides hz (hs z hz.le hb) with hu|hu
  · apply ht p hp a ha _ hu
    have hh : time true p L + 1 = p + L := by simp [time];omega
    have hg := congrArg (Nat.cast : ℕ → ℂ) hh
    push_cast at hg
    rw [← he,plane,plane,angle,angle]
    congr 2
    linear_combination hg
  · apply hf p hp a ha _ hu
    have hh : time false p L + 1 + L = p := by simp [time];omega
    have hg := congrArg (Nat.cast : ℕ → ℂ) hh
    push_cast at hg
    rw [← he,plane,plane,angle,angle]
    congr 2
    linear_combination hg

end LeanLibrary.PrimaryPhaseBounds
