module

public import LeanLibrary.ComplexDynamics.WindowStability.Schwarz

/-! WindowStability — Compact. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.WindowStability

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

open LeanLibrary.MarkedProjection

variable {U : Set ℂ} {ε δ : ℝ} {D' : ℕ → Set ℂ}

theorem compact_test (hp : p ≠ 0) (hk : 2 ≤ k) (ha : 0 < a) (ha' : a ≤ 2) (hb : 1 ≤ b) :
    ∃ V, IsCompact V ∧ V ⊆ basin ∧ ∃ R > (0:ℝ), ∃ N : ℕ, ∃ δ > (0:ℝ),
    ∀ n ≥ N, ∀ u ∈ ball (-1:ℂ) δ, ∃ D, IsOpen D ∧ PeriodicWindow.segment k p a b D n u ∧
      Metric.thickening R D ⊆ V ∧ InjOn mark (Metric.thickening R D) := by
  have ht : (-1:ℂ).im = 0 := by simp
  have hj : 0 < k := by omega
  have hn : basinᶜ.Nonempty :=
    ⟨1/2,by rw [← interior_basin];exact CuspInterior.not_inside⟩
  obtain ⟨hr,he⟩ := nonescaping (k+1)
  obtain ⟨Y,hY,hy,h⟩ := PeriodicWindow.compact ht hp hj hr (stays_filled he) basin_open hn
    ha ha' hb (in_basin ht hp hj ha b)
  obtain ⟨s,hs,hv⟩ := hY.exists_cthickening_subset_open basin_open hy
  obtain ⟨A,hA,B,hB,hH⟩ := eventually_prod_iff.mp h
  obtain ⟨N,hN⟩ := eventually_atTop.1 hA
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hB
  obtain ⟨r,hp',M,η,hη,hh⟩ := physical_buffer hp hk ha ha' hb
  let R := min (s/2) r
  have hR : 0 < R := lt_min (half_pos hs) hp'
  refine ⟨Metric.cthickening s Y,hY.cthickening,hv,R,hR,max M N,min η δ,lt_min hη hδ,?_⟩
  intro n hg u hu
  obtain ⟨D,ho,hD,_,hi⟩ := hh _ (le_trans (le_max_left _ _) hg) u
    (ball_subset_ball (min_le_left _ _) hu)
  have hc : PeriodicWindow.segment k p a b Y n u :=
    hH (hN n ((le_max_right _ _).trans hg)) (hd (ball_subset_ball (min_le_right _ _) hu))
  let W := D ∩ Metric.thickening R Y
  have hw : Metric.thickening R W ⊆ Metric.cthickening s Y := by
    refine (Metric.thickening_subset_of_subset R (show W ⊆ Metric.thickening R Y from
      inter_subset_right)).trans ((Metric.thickening_thickening_subset _ _ _).trans ?_)
    exact (Metric.thickening_mono (by have := min_le_left (s/2) r; dsimp [R];linarith) _).trans
      (Metric.thickening_subset_cthickening _ _)
  refine ⟨W,ho.inter Metric.isOpen_thickening,?_,hw,hi.mono ?_⟩
  · intro l hl hl'
    exact ⟨(hD l hl hl').1,(hD l hl hl').2,Metric.self_subset_thickening hR _ (hc l hl hl').2⟩
  · exact (Metric.thickening_subset_of_subset _ inter_subset_left).trans
      (Metric.thickening_mono (min_le_right _ _) _)

end LeanLibrary.WindowStability
