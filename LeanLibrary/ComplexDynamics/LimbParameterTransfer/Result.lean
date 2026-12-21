module

public import LeanLibrary.ComplexDynamics.LimbParameterTransfer.Chords

/-! LimbParameterTransfer — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LimbParameterTransfer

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


open LeanLibrary.RotationSheets LeanLibrary.LimbSheets LeanLibrary.TowerBarrier
open LeanLibrary.RationalSatelliteChains LeanLibrary.RotationTree LeanLibrary.SatelliteTower
open LeanLibrary.PrimaryCubicUpper LeanLibrary.RotationInverse
variable {x y : ℂ} {V : Set ℂ}

open LeanLibrary.PrimaryRotationSize

open LeanLibrary.FixedDepth LeanLibrary.HighTypeLimb LeanLibrary.RationalAttachments
variable {θ : ℚ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}

open LeanLibrary.SignedPrimarySize

open LeanLibrary.SignedPrimarySize LeanLibrary.Tuning LeanLibrary.SatelliteNesting
variable {E : (i : ℕ) → LevelSector (chainPeriod ang) mH ang roots i}
variable {c e : ℂ} {C : ℝ} {S : Set ℂ} {R : ℝ}

theorem cascade (h : FromMain ang (mH,roots)) (E : (i : ℕ) → LevelSector (chainPeriod ang) mH ang roots i)
    (hC : 0 ≤ C) (hb : UpperAt ang roots 0 C)
    (hx : param x ∈ sectorBody E n) :
    ‖turn x-1‖ ≤ 36*(C+1)*‖(ang 0:ℂ)‖ := by
  have ha : Prefix ang mH roots (0+1) := ⟨h.1,fun i _ => h.2.attaches i⟩
  have hy := (SignedPrimarySize.root ha).symm
  obtain ⟨V,hV,_⟩ := unique_satellite h 0 hy
  have hw := (E 0).data.wake
  have ht := satellite_two h.2 h.1 E 0
  have hc : param x ∈ sectorBody E 0 := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · exact hx
    exact inner_closed hw (deeper_body h.2 E hn hx)
  dsimp only at ht
  unfold sectorBody at hc
  rw [← hy] at hw ht hc
  have he := turn_external hw hc
  obtain ⟨hu,hh⟩ := image hw ht hV
  rw [← hh] at hc
  obtain ⟨z,hz,hz'⟩ := hc
  rw [same_size hz'.symm]
  have hz₀ : ‖turn z‖ ≤ 4 := external (hz'.symm ▸ he)
  have hh' : dist z (ang 0:ℂ) ≤ diam V :=
    (dist_le_diam_of_mem hV.1.closure ((insert_subset hu subset_closure) hz) hu).trans_eq
      (diam_closure _)
  have hg := hb _ hy _ hV
  simp only [chainPeriod,one_mul] at hg
  have hi := mul_le_mul_of_nonneg_left (angle_order_bound (h.2.large 0)) hC
  rw [← mul_div_assoc,mul_one] at hi
  have hm := dist_triangle z (ang 0:ℂ) 0
  rw [dist_zero_right,dist_zero_right] at hm
  have hj := exponential (y := 0) hz₀ (by norm_num [turn])
  rw [show turn 0 = 1 by simp [turn],dist_zero_right] at hj
  linarith

/-- Only the rotation diameter at the first and last attachment is
needed. The two lifts do not need compatible logarithmic branches. -/
theorem parameter_diameter (h : FromMain ang (mH,roots))
    (E : (i : ℕ) → LevelSector (chainPeriod ang) mH ang roots i)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : UpperAt ang roots 0 B) (hc : UpperAt ang roots n C) :
    diam (sectorBody E n) ≤ 648 * (B+1) * C * ‖(ang 0:ℂ)‖ / (chainPeriod ang (n+1):ℝ)^2 := by
  apply diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  obtain ⟨z,w,hz,hw,he,hf,hg⟩ := lift_chord h E hc hx hy
  subst x y
  refine (speed_bound he hf (cascade h E hB hb hx) (cascade h E hB hb hy)).trans ?_
  refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq ?_
  ring

end LeanLibrary.LimbParameterTransfer
