module

public import LeanLibrary.ComplexDynamics.PeriodicCharts.Initial

/-! PeriodicCharts — Transport. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodicCharts

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior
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

open LeanLibrary.BottcherWindow

open LeanLibrary.PathLimits
variable {P : ℕ → J → ℂ} {S : Set ℂ}

open LeanLibrary.ExitAngle

open LeanLibrary.FirstExitChart

variable {D : Set ℂ} {y : ℂ} {R : ℝ} {G : ℂ → ℂ}

open LeanLibrary.ReturnUniformization

variable {A : J → ℂ} {W : ℕ → J → ℂ}

open LeanLibrary.LavaursBoundary

open LeanLibrary.CuspChart

open scoped ComplexConjugate
open LeanLibrary.MirrorLine

open LeanLibrary.TransitStrip

local notation "E" => extendFrom half

open LeanLibrary.CuspAccess

open LeanLibrary.SuccessiveCharts

local notation "Δ" => IncomingBasin.gap

open LeanLibrary.IncomingCompactness

open LeanLibrary.TransitEnds

open LeanLibrary.PostcriticalDisk LeanLibrary.InverseArc LeanLibrary.LavaursFibers
variable {A : J → ℂ}

open LeanLibrary.TransitPullback

open LeanLibrary.LavaursAccess

variable {p : ℤ}
local notation "off" => CuspChart.offset

theorem Closed.transported (H : Closed p t k F) (hp : p ≠ 0) (hk : 0 < k)
    (H₁ : Profile d u (label d p) k t 0 F) (H₂ : Profile d u (label d p) (k+1) t 0 G)
    (hE : Extension G x) (hw : w ∈ edge) (hn : w ≠ off p) :
    E G w ∈ basin ∧ lavaurs t (E G w) = E F w := by
  obtain ⟨_,he⟩ := H.extension
  let f (r : ℝ) : ℂ := w+r
  have hc : Continuous f := by unfold f; fun_prop
  have hi : MapsTo f (Ioi 0) half := by
    intro r hr
    show 0 < (w+r).re
    rw [add_re,ofReal_re]
    exact add_pos_of_nonneg_of_pos hw hr
  have hs := H.secure hp hk
  apply retain (f := G ∘ f) (H.domain _ hw hn 0 hk)
    (H₂.analytic.continuousOn.comp hc.continuousOn hi)
    ((SuccessiveCharts.inside H₁ H₂ hs).comp hi) ((hE.finite _ hw).comp (approach_half hw))
  refine ((he.finite _ hw).comp (approach_half hw)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hv := SuccessiveCharts.transfer H₁ H₂ hs (fun i => period p (d i)) (hi hr)
  rw [ofReal_zero,zero_add] at hv
  exact hv.symm

theorem Closed.next (H : Closed p t k F) (hp : p ≠ 0) (hk : 0 < k)
    (H₁ : Profile d u (label d p) k t 0 F) (H₂ : Profile d u (label d p) (k+1) t 0 G)
    (hi : MapsTo G half (escaping t (k+1))) : Closed p t (k+1) G := by
  obtain ⟨x,hE⟩ := extended H₂ (Nat.succ_pos k) hi
  refine ⟨⟨x,hE⟩,fun w hw hn => ?_⟩
  obtain ⟨hb,he⟩ := H.transported hp hk H₁ H₂ hE hw hn
  intro i hi
  cases i with
  | zero => exact hb
  | succ i =>
    rw [iterate_succ_apply,he]
    exact H.domain w hw hn i (Nat.lt_of_succ_lt_succ hi)

theorem all_zero (ht : t.im = 0) (hp : p ≠ 0) (hk : 0 < k)
    (H : Profile d u (label d p) k t 0 F) :
    MapsTo F half (escaping t k) ∧ Closed p t k F := by
  induction k, hk using Nat.le_induction generalizing d u F with
  | base => exact ⟨(first_component (a := (p:ℝ)) H).1,initial H ht⟩
  | succ k hk ih =>
    obtain ⟨l,G,hl,hg⟩ := BottcherWindow.extract H.times H.phases H.unit (precursor H)
    have hG : Profile (d ∘ l) (u ∘ l) (label (d ∘ l) p) k t 0 G := hg
    have H' := subprofile H hl.tendsto_atTop
    obtain ⟨hi,hc⟩ := ih hG
    have hf := (adjacent hG H' (hc.secure hp hk) (fun _ => period p _) hi).1
    exact ⟨hf,hc.next hp hk hG H' hf⟩

end LeanLibrary.PeriodicCharts
