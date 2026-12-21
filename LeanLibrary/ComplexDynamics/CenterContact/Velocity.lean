module

public import LeanLibrary.ComplexDynamics.CenterContact.Harnack

/-! CenterContact — Velocity. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CenterContact

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.MovingPhase LeanLibrary.TransitTranslation
open LeanLibrary.AnalyticMotion LeanLibrary.PhaseAccuracy LeanLibrary.QuadraticShot

variable {J m : ℕ} {T : ℝ}

open LeanLibrary.CuspMirror LeanLibrary.MeridianArc LeanLibrary.TransitAlignment
open LeanLibrary.OrbitComparison LeanLibrary.HyperbolicComponents
open LeanLibrary.ExteriorLogarithm LeanLibrary.InouShishikura LeanLibrary.Tuning
open scoped ComplexConjugate

variable {L : Ultrafilter ℕ} {U : ℕ → ℂ}
open LeanLibrary.LiftedFamily

open LeanLibrary.RotationTree LeanLibrary.RationalAttachments LeanLibrary.SatelliteTower
open LeanLibrary.InnerMultiplier LeanLibrary.CardioidPortrait LeanLibrary.MirrorLine
open LeanLibrary.BlockFraction LeanLibrary.BoundaryExtension
variable {g : ℂ → ℂ} {B C : ℝ} {D : Set ℂ}
open LeanLibrary.RationalSatelliteChains

open LeanLibrary.MarkedCenter LeanLibrary.RotationSheets LeanLibrary.ReturnRecognition
open LeanLibrary.SatelliteTangency
variable {F H : ℂ → ℂ} {θ : ℚ} {p q : ℕ}

theorem differentiate_section (ha : param x ≠ 1/4)
    (hc : ContinuousAt g 1) (hx : g 1 = x) (h₁ : H 1 = param x)
    (hh : EqOn (param ∘ g) H disk) (hd : DifferentiableAt ℂ H 1) :
    HasDerivWithinAt g ((deriv param x)⁻¹ * deriv H 1) disk 1 := by
  have hp := (param_analytic x).hasStrictDerivAt
  have hn := param_ne ha
  have hi := hp.to_localInverse hn
  rw [← h₁] at hi
  apply (hi.hasDerivAt.comp 1 hd.hasDerivAt).hasDerivWithinAt.congr_of_eventuallyEq
  · have ht : Tendsto g (𝓝 1) (𝓝 x) := hx ▸ hc.tendsto
    have hu := ht.eventually (hp.eventually_left_inverse hn)
    filter_upwards [self_mem_nhdsWithin,hu.filter_mono nhdsWithin_le_nhds] with z hz hz'
    rw [comp_apply,← hh hz,comp_apply]
    exact hz'.symm
  rw [comp_apply,h₁,hx]
  exact (hp.eventually_left_inverse hn).self_of_nhds.symm

theorem primary_velocity (hq : 1 < θ.den)
    (hs : Step 1 θ.den mainCardioid θ (D,param θ))
    (hg : Inside θ.den D θ g) :
    HasDerivWithinAt g (-1 / (kappa * (θ.den:ℂ)^2)) disk 1 := by
  let R := ‖(θ:ℂ)‖+1
  obtain ⟨c,H,hc,e,he⟩ := (RotationTree.start R).physical
  rw [hc] at hs
  obtain ⟨b,G,rfl,e',h₁,he'⟩ := aligned Nat.one_pos e hq hs
  have hr : IsPrimitiveRoot (turn (θ:ℂ)) θ.den := by
    simpa [rotation,turn,kappa,mul_assoc,mul_comm,mul_left_comm] using angle_order θ
  have hh := SatelliteTangency.derivative_ratio Nat.one_pos hq e e' hr he'
  have hu : (θ:ℂ) ∈ ball (0:ℂ) R := mem_ball_zero_iff.mpr (lt_add_one _)
  have hj : deriv param θ = deriv H (turn θ) * (turn θ * kappa) :=
    (boundary_data e (P := id) (fun _ _ => analyticAt_id) hu (by simp) he).2.deriv
  have ha := not_cusp Nat.one_pos hq hs.2
  have hn := param_ne ha
  have hf : EqOn (param ∘ g) G disk := by
    intro w hw
    obtain ⟨h,h'⟩ := hg.physical w hw
    have h₀ := e'.inside.left h
    rw [one_mul,h'] at h₀
    exact h₀.symm
  have hl := differentiate_section ha hg.at_one hg.anchor h₁ hf
    (e'.analytic 1 (mem_closedBall_zero_iff.mpr norm_one.le)).differentiableAt
  have hk := kappa_size.2.2
  have hq' := Nat.cast_ne_zero (R := ℂ) |>.mpr θ.den_ne_zero
  suffices (deriv param θ)⁻¹ * deriv G 1 = -1 / (kappa * (θ.den:ℂ)^2) by
    rwa [this] at hl
  field_simp
  rw [hj]
  linear_combination kappa * hh

end LeanLibrary.CenterContact
