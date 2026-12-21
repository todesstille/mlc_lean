module

public import LeanLibrary.ComplexDynamics.CanonicalRayCharts.Uniqueness

/-! CanonicalRayCharts — Pair. -/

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

def pairSet (F G : ℂ → ℂ) (a b : ℝ) :=
  initialSlice F b ∪ closure (finalSlice G (a/2))

theorem common_limit (hp : p ≠ 0) (hk : 0 < k) (ha : 0 < a)
    (H : Canonical p k F) (H' : Canonical p (k+1) G)
    (he : pairSet F G a b ⊆ D) : contains (-1) k p a b D := by
  intro d u f g hf hg
  obtain ⟨_,h₁⟩ := canonical_unique hp hk ⟨d,u,hf⟩ H
  obtain ⟨h₂,_⟩ := canonical_unique hp (Nat.succ_pos _) ⟨d,u,hg⟩ H'
  constructor
  · rintro _ ⟨r,hr,rfl⟩
    exact he (Or.inl ⟨r,hr,(h₁ (real_edge hr.1)).symm⟩)
  · rintro _ ⟨r,hr,rfl⟩
    exact he (Or.inr (subset_closure ⟨r,hr,(h₂ (real_half ((half_pos ha).trans_le hr))).symm⟩))

theorem pair_neighborhood (hp : p ≠ 0) (hk : 2 ≤ k) (ha : 0 < a)
    (H : Canonical p k F) (H' : Canonical p (k+1) G) (b : ℝ) :
    IsCompact (pairSet F G a b) ∧ ∃ V, IsOpen V ∧ pairSet F G a b ⊆ V ∧
      V ⊆ basin ∧ InjOn mark V := by
  have ht : (-1:ℂ).im = 0 := by simp
  have hk' : 0 < k := by omega
  obtain ⟨_,_,hG⟩ := H'
  obtain ⟨l,f,hl,hf⟩ := BottcherWindow.extract hG.times hG.phases hG.unit (precursor hG)
  have he := subprofile hG hl.tendsto_atTop
  obtain ⟨V,ho,hV,hi,δ,hδ,hd⟩ := neighborhood hp hk (half_pos ha) b hf he
  have hc := (Metric.self_subset_thickening hδ _).trans hd
  obtain ⟨_,h₁⟩ := canonical_unique hp hk' H ⟨_,_,hf⟩
  obtain ⟨_,_,hF⟩ := H
  obtain ⟨_,hx⟩ := (all_zero ht hp hk' hF).2.extension
  have hy := (independent hp ht hk' (fun j _ => (nonescaping j).2) hF hG).1
  have hs : pairSet F G a b ⊆ V := by
    rintro z (⟨r,hr,rfl⟩|hz)
    · exact hc (Or.inl ⟨r,hr,(h₁ (real_edge hr.1)).symm⟩)
    · rcases final_closure hy (half_pos ha) hz with h | h
      · rw [h,h₁ zero_edge]
        apply hd
        have hclose : E f 0 ∈ closure (finalSlice G (a/2)) := by rwa [← h₁ zero_edge,← h]
        exact Metric.closure_subset_thickening hδ _
          (closure_mono subset_union_right hclose)
      · exact hc (Or.inr h)
  have hh : IsCompact (pairSet F G a b) := (filled_compact _).of_isClosed_subset
    ((initial_compact hx b).isClosed.union isClosed_closure) (fun _ hz => stays_filled (hV (hs hz)))
  exact ⟨hh,V,ho,hs,hV,hi⟩

end LeanLibrary.CanonicalRayCharts
