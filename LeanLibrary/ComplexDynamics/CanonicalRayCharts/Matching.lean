module

public import LeanLibrary.ComplexDynamics.CanonicalRayCharts.Exit

/-! CanonicalRayCharts — Matching. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CanonicalRayCharts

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

open LeanLibrary.PeriodicCharts

open LeanLibrary.ChartAttachment

open LeanLibrary.PeriodicWindow

open LeanLibrary.PeriodicWindow LeanLibrary.HornAttraction LeanLibrary.LogarithmicRotation

open LeanLibrary.MarkedProjection LeanLibrary.HornRamification
open LeanLibrary.TransitTranslation LeanLibrary.QuadraticShot
local notation "ω" => (Ultrafilter.of (atTop : Filter ℕ))
variable {d' : ℕ → ℕ} {u' : ℕ → ℂ}

/-- The matching also includes the two ends of the real arc. -/
theorem preceding (hp : p ≠ 0) (ht : t.im = 0) (hk : 0 < k)
    (H : Profile d u (label d p) (k+1) t 0 G) :
    ∃ d' u' F, Profile d' u' (label d' p) k t 0 F ∧ Extension G (E F 0) ∧
      lavaurs t (E G 0) = E F 0 ∧ EqOn (lavaurs t ∘ G) F half := by
  obtain ⟨l,F,hl,hF⟩ := BottcherWindow.extract H.times H.phases H.unit (precursor H)
  have HH := subprofile H hl.tendsto_atTop
  have hs := (all_zero ht hp hk hF).2.secure hp hk
  obtain ⟨ha,hb,_⟩ := marked_chain ht hp hk hF HH
  refine ⟨_,_,_,hF,ha,hb,fun w hw => ?_⟩
  simpa only [comp_apply,ofReal_zero,zero_add] using
    SuccessiveCharts.transfer hF HH hs (fun i => period p _) hw

theorem equal_edge (he : EqOn F G half) (hf : Extension F x) (hw : w ∈ edge) :
    E G w = E F w := by
  apply extendFrom_eq (edge_closure hw)
  apply (hf.finite _ hw).congr'
  exact (eventually_mem_nhdsWithin).mono fun _ hz => he hz

theorem lift_unique (ha : AnalyticOnNhd ℂ F half) (hb : AnalyticOnNhd ℂ G half)
    (hf : Extension F x) (hg : Extension G x) (he : EqOn (lavaurs t ∘ F) (lavaurs t ∘ G) half)
    (hi : ∃ U ∈ 𝓝 x, InjOn (lavaurs t) U) : EqOn F G half := by
  obtain ⟨U,hu,h⟩ := hi
  obtain ⟨V,hv,ho,hx⟩  := _root_.mem_nhds_iff.mp hu
  obtain ⟨r,⟨hf',hg'⟩,hr⟩ := (((real_infinity hf).eventually (ho.mem_nhds hx) |>.and
    ((real_infinity hg).eventually (ho.mem_nhds hx))).and (eventually_gt_atTop 0)).exists
  have hm := real_half hr
  apply ha.eqOn_of_preconnected_of_eventuallyEq hb half_convex.isPreconnected hm
  filter_upwards [half_open.mem_nhds hm,
    (ha _ hm).continuousAt.eventually (ho.mem_nhds hf'),
    (hb _ hm).continuousAt.eventually (ho.mem_nhds hg')] with w hw hf'' hg''
  exact h (hv hf'') (hv hg'') (he hw)

end LeanLibrary.CanonicalRayCharts
