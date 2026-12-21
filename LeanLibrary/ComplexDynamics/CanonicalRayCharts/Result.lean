module

public import LeanLibrary.ComplexDynamics.CanonicalRayCharts.Pair

/-! CanonicalRayCharts — Result. -/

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

/-- The compact neighborhood, the reference disk for perturbations and the
lower chord bound can all be fixed before the physical parameters are chosen. -/
theorem shared_window (hp : p ≠ 0) (hk : 2 ≤ k) (ha : 0 < a) (ha' : a ≤ 2) (hb : 1 ≤ b)
    (H : Canonical p k F) (H' : Canonical p (k+1) G)
    (ho : IsOpen D) (hw : pairSet F G a b ⊆ D) :
    ∃ Y V, IsCompact Y ∧ IsCompact V ∧ pairSet F G a b ⊆ interior Y ∧ Y ⊆ interior V ∧
      V ⊆ D ∩ basin ∧ InjOn mark V ∧
      (∃ c > (0:ℝ), ∃ ε > (0:ℝ), ∀ f : ℂ → ℂ, DifferentiableOn ℂ f V →
        (∀ w ∈ V, dist (f w) (mark w) ≤ ε) →
        InjOn f Y ∧ ∀ x ∈ Y, ∀ y ∈ Y, c * dist x y ≤ dist (f x) (f y)) ∧
      ∃ N : ℕ, ∃ δ > (0:ℝ), ∀ n ≥ N, ∀ u ∈ ball (-1:ℂ) δ,
        PeriodicWindow.segment k p a b (interior Y) n u := by
  obtain ⟨hc,U,hU,hs,hu,hi⟩ := pair_neighborhood hp hk ha H H' b
  let S := pairSet F G a b
  obtain ⟨r,hr,hV⟩ := hc.exists_cthickening_subset_open (ho.inter hU) (subset_inter hw hs)
  let V := cthickening r S
  let Y := cthickening (r/2) S
  have hsY : S ⊆ interior Y :=
    (Metric.self_subset_thickening (half_pos hr) S).trans
      (interior_maximal (Metric.thickening_subset_cthickening _ _) Metric.isOpen_thickening)
  have hy : Y ⊆ interior V :=
    (Metric.cthickening_subset_thickening' hr (half_lt_self hr) S).trans
      (interior_maximal (Metric.thickening_subset_cthickening _ _) Metric.isOpen_thickening)
  have hv : V ⊆ D ∩ basin := hV.trans (inter_subset_inter Subset.rfl hu)
  have hin : InjOn mark V := hi.mono (hV.trans inter_subset_right)
  refine ⟨Y,V,hc.cthickening,hc.cthickening,hsY,hy,hv,hin,?_,?_⟩
  · have hy' : IsCompact Y := hc.cthickening
    obtain ⟨s,hp',hw'⟩ := hy'.exists_thickening_subset_open isOpen_interior hy
    have hh := hw'.trans interior_subset
    obtain ⟨c,hc',ε,hε,h⟩ := WindowStability.stability hp'
    refine ⟨c,hc',ε,hε,fun f hf he => ?_⟩
    have hl := h Y ⟨hh.trans (hv.trans inter_subset_right),hin.mono hh⟩ f (hf.mono hh)
      (fun z hz => he z (hh hz))
    refine ⟨?_,hl⟩
    intro x hx y hy heq
    have hg := hl x hx y hy
    rw [heq,dist_self] at hg
    by_contra hn
    exact (mul_pos hc' (dist_pos.mpr hn)).not_ge hg
  · have hn := nonescaping (k+1)
    have hh := PeriodicWindow.uniform (by simp : (-1:ℂ).im = 0) hp (by omega : 0 < k)
      hn.1 (stays_filled hn.2) isOpen_interior ha ha' hb
      (common_limit hp (by omega) ha H H' hsY)
    obtain ⟨A,hA,B,hB,hH⟩ := eventually_prod_iff.mp hh
    obtain ⟨N,hN⟩ := eventually_atTop.1 hA
    obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hB
    exact ⟨N,δ,hδ,fun n hn _ hh => hH (hN n hn) (hd hh)⟩

end LeanLibrary.CanonicalRayCharts
