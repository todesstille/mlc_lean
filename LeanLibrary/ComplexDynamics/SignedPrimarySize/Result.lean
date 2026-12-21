module

public import LeanLibrary.ComplexDynamics.SignedPrimarySize.Mirror

/-! SignedPrimarySize — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedPrimarySize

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

def Sized (C : ℝ) (p : ℕ) (x : ℂ) :=
  (∃! V, BoundedLimb x V) ∧ ∀ V, BoundedLimb x V →
    C⁻¹/(p:ℝ)^2 < diam V ∧ diam V < C/(p:ℝ)^2

theorem Sized.mirror {C : ℝ} (h : Sized C p (reflect x)) : Sized C p x := by
  obtain ⟨⟨D,hD,hu⟩,hh⟩ := h
  have hb := image_limb hD
  rw [twice] at hb
  refine ⟨⟨_,hb,fun V hV => ?_⟩,fun V hV => ?_⟩
  · rw [← hu _ (image_limb hV),twice_set]
  simpa only [reflect_iso.diam_image] using hh _ (image_limb hV)

theorem signed :
    ∃ C : ℝ, 1 < C ∧ ∀ p : ℕ, 1 < p → ∀ x,
      param x = param ((p:ℂ)⁻¹) ∨ param x = param (-(p:ℂ)⁻¹) → Sized C p x := by
  obtain ⟨C,hC,h⟩ := PrimaryRotationSize.unit_fraction
  refine ⟨C,hC,fun p hp x hx => ?_⟩
  rcases hx with he|he
  · exact h p hp x (by simpa [plane,angle] using he)
  apply Sized.mirror
  apply h p hp
  rw [parameter,he,← parameter]
  simp [reflect,plane,angle]

theorem single (h : Short 1 θ) :
    1 < θ.den ∧ (θ = (θ.den:ℚ)⁻¹ ∨ θ = -(θ.den:ℚ)⁻¹) := by
  obtain ⟨w,hn,hd,hl,rfl⟩ := h
  cases w with
  | nil => contradiction
  | cons d l =>
    obtain ⟨e,p⟩ := d
    have hg := hd (e,p) List.mem_cons_self
    have hp : 1 < p := hg.2
    have hn' : p ≠ 0 := by omega
    have hh : l = [] := by simpa using hl
    subst l
    rcases (show e = 1 ∨ e = -1 from hg.1) with rfl|rfl <;>
      simp [valueCF,neg_div,hn',hp]

theorem root {n : ℕ} (h : Prefix ang mH roots (n+1)) :
    roots 0 = param (ang 0:ℂ) := by
  obtain ⟨z,hz,he⟩ := (h.attaches 0 (Nat.zero_lt_succ n)).2.2
  have hc : quadraticMap (roots 0) z = z := hz.2.1
  have hh := FixedPairUniqueness.fixed_multiplier_cardioid hc
  change Dynamics.periodicMultiplier (quadraticMap (roots 0)) 1 z = rotation (ang 0) at he
  rw [Dynamics.periodicMultiplier,iterate_one] at he
  rw [hh,he]
  rfl

theorem first_bound :
    ∃ C : ℝ, 1 < C ∧ ∀ {ang mH roots n}, Prefix ang mH roots (n+1) →
      Short 1 (ang 0) → ∀ x, param x = roots 0 → Sized C (ang 0).den x := by
  obtain ⟨C,hC,h⟩ := signed
  refine ⟨C,hC,?_⟩
  intro ang mH roots n hp hs x hx
  obtain ⟨h₁,h₂⟩ := single hs
  apply h _ h₁
  rw [hx,root hp]
  exact h₂.imp (fun he => congrArg param (by simpa using congrArg (Rat.cast : ℚ → ℂ) he))
    (fun he => congrArg param (by simpa using congrArg (Rat.cast : ℚ → ℂ) he))

/-- The first layer of the full fixed-depth specification. -/
theorem first : FixedDepth.Estimate 1 1 := by
  obtain ⟨C,hC,h⟩ := first_bound
  refine ⟨1,one_pos,C,hC,?_⟩
  intro ang mH roots n hn hp hs _ y hy
  have hn' : n = 0 := by omega
  subst n
  simpa [Sized] using h hp (hs 0 le_rfl) y hy

end LeanLibrary.SignedPrimarySize
