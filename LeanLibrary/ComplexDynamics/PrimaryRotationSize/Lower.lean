module

public import LeanLibrary.ComplexDynamics.PrimaryRotationSize.Upper

/-! PrimaryRotationSize — Lower. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrimaryRotationSize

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

open LeanLibrary.RationalAttachments LeanLibrary.HighTypeLimb

theorem denom (hp : 1 < p) : ((p:ℚ)⁻¹).den = p := by
  have hn : (p:ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [Rat.den_inv_of_ne_zero hn]
  simp

theorem first_step (hp : 1 < p) :
    ∃ H, RationalAttachments.Step 1 ((p:ℚ)⁻¹).den mainCardioid ((p:ℚ)⁻¹) (H,plane p 0) := by
  have hd : 1 < ((p:ℚ)⁻¹).den := by rwa [denom hp]
  obtain ⟨⟨H,c⟩,h,_⟩ := rational_step Nat.one_pos hd (cardioid_component fixed_locus)
  have he : c = plane p 0 := by
    obtain ⟨z,hz,he⟩ := h.2.2
    have hc : quadraticMap c z = z := hz.2.1
    have hh := FixedPairUniqueness.fixed_multiplier_cardioid hc
    change Dynamics.periodicMultiplier (quadraticMap c) 1 z = _ at he
    rw [Dynamics.periodicMultiplier,iterate_one] at he
    rw [hh,he]
    simp [plane,angle,param,turn,kappa,rotation]
  rw [← he]
  exact ⟨H,h⟩

theorem large_lower : ∃ c > (0:ℝ), ∀ᶠ p : ℕ in atTop,
    ∀ x, param x = plane p 0 → ∀ V, BoundedLimb x V → c/(p:ℝ)^2 < diam V := by
  obtain ⟨M,hM,C,hC,h⟩ := high_type_diameter
  refine ⟨C⁻¹/2,div_pos (inv_pos.mpr (by linarith)) (by norm_num),?_⟩
  filter_upwards [eventually_ge_atTop M] with p hp
  have hp' : 1 < p := by omega
  obtain ⟨H,hH⟩ := first_step hp'
  let A (i : ℕ) := (p:ℚ)⁻¹
  let G (i : ℕ) := if i = 0 then mainCardioid else H
  let W (i : ℕ) := plane p 0
  have hh : Prefix A G W (0+1) := by
    refine ⟨rfl,fun i hi => ?_⟩
    rw [show i = 0 by omega]
    exact hH
  have ht (i : ℕ) (_ : i ≤ 0) : HT M (A i) := by
    refine ⟨[(1,p)],by simp,?_,?_⟩
    · simp [digits,hp]
    · simp [valueCF,A]
  intro x hx V hV
  have hd := (h hh ht x hx).2 V hV
  simpa [A,show p ≠ 0 by omega] using hd

theorem positive (hp : 1 < p) (hV : BoundedLimb (angle p 0) V) : 0 < diam V := by
  have ht := ((model hp (x := angle p 0) rfl).2 V hV).1
  obtain ⟨hb,y,hy,he⟩ := hV
  have hm : y ∈ V := he.symm ▸ mem_connectedComponentIn hy
  have hn : y ≠ angle p 0 := hy.2
  rw [← diam_closure]
  exact diam_pos ⟨y,subset_closure hm,_,ht,hn⟩ hb.closure

end LeanLibrary.PrimaryRotationSize
