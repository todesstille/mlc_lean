module

public import LeanLibrary.ComplexDynamics.BottcherWindow.Bound

/-! BottcherWindow — Profile. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BottcherWindow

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
local notation "J" => unitInterval
local notation "K" => filled (1/4)

open LeanLibrary.RayCutTest LeanLibrary.CriticalSymmetry

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LavaursCapture LeanLibrary.BasinTransit
local notation "Q" => quadraticMap (1/4)

open LeanLibrary.TransitWindow LeanLibrary.HighPotential LeanLibrary.JuliaLevels
variable {c e z x w t : ℂ} {n k m j : ℕ} {a b r h : ℝ} {F : ℂ → ℂ}
variable {d : ℕ → ℕ} {u v θ : ℕ → ℂ}

def frame (d : ℕ → ℕ) (u θ : ℕ → ℂ) (k n : ℕ) :=
  chart (plane (d n) (u n)) (θ n) (factor (d n) k)

structure Profile (d : ℕ → ℕ) (u θ : ℕ → ℂ) (k : ℕ) (t : ℂ) (h : ℝ)
    (F : ℂ → ℂ) : Prop where
  times : Tendsto d atTop atTop
  phases : Tendsto u atTop (𝓝 t)
  unit : ∀ i, ‖θ i‖ = 1
  critical : Tendsto (fun n => height (d n) (u n) k 0) atTop (𝓝 h)
  analytic : AnalyticOnNhd ℂ F half
  limit : TendstoLocallyUniformlyOn (frame d u θ k) F atTop half

theorem extract (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (he : ∀ i, ‖θ i‖ = 1) (hh : Tendsto (fun n => height (d n) (u n) k 0) atTop (𝓝 h)) :
    ∃ (l : ℕ → ℕ) (F : ℂ → ℂ), StrictMono l ∧
      Profile (d ∘ l) (u ∘ l) (θ ∘ l) k t h F := by
  obtain ⟨A,hA⟩ := hh.bddAbove_range
  have hb : TauCeti.IsLocallyBoundedOn (frame d u θ k) half := by
    apply TauCeti.isLocallyBoundedOn_def.mpr
    intro D hi hc
    obtain ⟨B,hB⟩ := hc.bddAbove_image continuous_re.continuousOn
    refine ⟨4 * Real.exp (A+B),fun i w hw => ?_⟩
    exact bound (he i) (hi hw) (hA (mem_range_self i)) (hB (mem_image_of_mem _ hw))
  obtain ⟨l,G,hl,hg,hf⟩ := TauCeti.montel half_open
    (fun n => (regular (he n) (pos_factor (d n) k) (plane (d n) (u n))).differentiableOn) hb
  exact ⟨l,G,hl,hd.comp hl.tendsto_atTop,hu.comp hl.tendsto_atTop,fun i => he _,
    hh.comp hl.tendsto_atTop,hg.analyticOnNhd half_open,hf⟩

theorem Profile.moving (H : Profile d u θ k t h F) (hw : w ∈ half)
    (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => frame d u θ k n (v n)) atTop (𝓝 (F w)) :=
  H.limit.tendsto_comp (H.analytic.continuousOn _ hw) hw
    (tendsto_nhdsWithin_iff.mpr ⟨hv,hv.eventually (half_open.mem_nhds hw)⟩)

theorem Profile.point (H : Profile d u θ k t h F) (hw : w ∈ half) :
    Tendsto (fun n => frame d u θ k n w) atTop (𝓝 (F w)) :=
  H.limit.tendsto_at hw

theorem Profile.nonnegative (H : Profile d u θ k t h F) : 0 ≤ h := by
  refine ge_of_tendsto H.critical (Eventually.of_forall fun i => ?_)
  exact mul_nonneg (pos_factor _ _).le (Polynomial.dynamicalGreen_nonneg (by simp) _)

end LeanLibrary.BottcherWindow
