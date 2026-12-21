module

public import LeanLibrary.ComplexDynamics.PrimaryPhaseBounds.Strip

/-! PrimaryPhaseBounds — Times. -/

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

def time (up : Bool) (p L : ℕ) := if up then p+L-1 else p-L-1

theorem times (up : Bool) {L : ℕ} (h : (D+3)*L+1 ≤ p) :
    let N := time up p L + 1
    (N = p + L ∨ N + L = p) ∧ L ≤ N ∧
    N + L ≤ p+p ∧ p*D ≤ N*(D+1) := by
  have hh : D*L+L+L+L+1 ≤ p := by rw [Nat.add_mul] at h;omega
  dsimp only
  cases up
  · have he : time false p L + 1 + L = p := by simp [time];omega
    refine ⟨Or.inr he,?_,?_,?_⟩
    · omega
    · omega
    · conv => lhs;rw [← he,Nat.add_mul,Nat.mul_comm L D]
      rw [Nat.mul_succ]
      omega
  · have he : time true p L + 1 = p + L := by simp [time];omega
    refine ⟨Or.inl he,?_,?_,?_⟩
    · omega
    · omega
    · rw [he,Nat.mul_succ,Nat.add_mul];omega

theorem bound {L : ℕ} (up : Bool) (h : (D+3)*L+1 ≤ p)
    (ha : a ∈ Icc ((2:ℝ)^(p*D))⁻¹ (1/4^p)) :
    1/TransitWindow.factor (time up p L) (D+1) ≤ a ∧
    TransitWindow.factor (time up p L) 1 * a ≤ 1/2^L := by
  obtain ⟨_,_,he,hh⟩ := times up h
  simp only [TransitWindow.factor,mul_one]
  constructor
  · refine le_trans ?_ ha.1
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hh)
  · refine le_trans (mul_le_mul_of_nonneg_left ha.2 (by positivity)) ?_
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul,← pow_add,show (4:ℝ)^p = 2^(p+p) by rw [pow_add,← mul_pow];norm_num]
    exact pow_le_pow_right₀ (by norm_num) he

theorem shifted (up : Bool) (hl : Tendsto l atTop atTop)
    (hh : ∀ i, (D+3)*l i+1 ≤ q i) (m : ℕ) :
    alternative (fun i => time up (q i) (l i)) q (D+1) m := by
  have hg (i : ℕ) : D*l i+l i+l i+l i+1 ≤ q i := by
    have h := hh i
    rw [Nat.add_mul] at h
    omega
  have hq : Tendsto q atTop atTop :=
    tendsto_atTop_mono (fun i => by have := hg i;omega) hl
  intro j hj
  have ht : Tendsto (fun i => q i - (j+1)*l i) atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) hl
    have hu := Nat.mul_le_mul_right (l i) hj
    rw [Nat.succ_mul D] at hu
    have := hg i
    omega
  cases up
  · have he : ∀ᶠ i in atTop, time false (q i) (l i) + 1 + l i = q i := by
      refine Eventually.of_forall fun i => ?_
      have := hg i
      simp only [time,Bool.false_eq_true,ite_false]
      omega
    rcases Nat.eq_zero_or_pos j with h|h
    · exact Or.inr ⟨h,tiny hq hl he m⟩
    exact Or.inl (shorter hl ht he h m)
  · refine Or.inl (longer hl ht ?_ m)
    refine Eventually.of_forall fun i => ?_
    have := hg i
    simp only [time,ite_true]
    omega

end LeanLibrary.PrimaryPhaseBounds
