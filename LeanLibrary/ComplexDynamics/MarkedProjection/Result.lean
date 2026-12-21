module

public import LeanLibrary.ComplexDynamics.MarkedProjection.Neighborhood

/-! MarkedProjection — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedProjection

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

theorem patch_mono {δ ε : ℝ} (h : patch k p a b δ n t) (he : ε ≤ δ) : patch k p a b ε n t := by
  obtain ⟨D,ho,hs,hh,hi⟩ := h
  have ht := Metric.thickening_mono he D
  exact ⟨D,ho,hs,ht.trans hh,hi.mono ht⟩

theorem uniform (hp : p ≠ 0) (hk : 2 ≤ k) (ha : 0 < a) (ha' : a ≤ 2) (hb : 1 ≤ b) :
    ∀ᶠ v in ((atTop : Filter ℕ) ×ˢ 𝓝 (-1:ℂ)) ×ˢ 𝓝[>] (0:ℝ),
      patch k p a b v.2 v.1.1 v.1.2 := by
  by_contra hn
  obtain ⟨v,hv,hn'⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hn)
  let d (n : ℕ) := (v n).1.1
  let u (n : ℕ) := (v n).1.2
  have hh : Tendsto (fun n => height (d n) (u n) (k+1) 0) atTop (𝓝 0) := by
    obtain ⟨hr,he⟩ := nonescaping (k+1)
    have hh := height_limit hv.fst.fst hv.fst.snd (tendsto_const_nhds (x := (0:ℂ))) hr
    rw [show value (-1) (k+1) 0 = 0 from potential_zero.mpr (stays_filled he)] at hh
    exact hh
  obtain ⟨l,G,hl,hG⟩ := BottcherWindow.extract (θ := label d p)
    hv.fst.fst hv.fst.snd (fun _ => direction_norm _) hh
  obtain ⟨m,F,hm,hF⟩ := BottcherWindow.extract hG.times hG.phases hG.unit (precursor hG)
  have he := subprofile hG hm.tendsto_atTop
  obtain ⟨δ,hδ,he'⟩ := eventually_patch hp hk ha ha' hb hF he
  have ht := (hv.snd.mono_right nhdsWithin_le_nhds).comp (hl.tendsto_atTop.comp hm.tendsto_atTop)
  obtain ⟨i,hi,hu⟩ := (he'.and (ht.eventually (gt_mem_nhds hδ))).exists
  exact hn' (l (m i)) (patch_mono hi (le_of_lt hu))

/-- The injectivity part of Proposition 6.3 on a physical segment of
Proposition 6.4, with a radius independent of both phase and denominator.
The neighborhood may be selected separately for each segment. -/
theorem physical_buffer (hp : p ≠ 0) (hk : 2 ≤ k) (ha : 0 < a) (ha' : a ≤ 2) (hb : 1 ≤ b) :
    ∃ R > (0:ℝ), ∃ N : ℕ, ∃ δ > (0:ℝ), ∀ n ≥ N, ∀ u ∈ ball (-1:ℂ) δ, patch k p a b R n u := by
  obtain ⟨A,hA,B,hB,hH⟩ := eventually_prod_iff.mp (uniform hp hk ha ha' hb)
  obtain ⟨R,hR,hr⟩ := (hB.and (show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioi 0 from
    self_mem_nhdsWithin)).exists
  obtain ⟨I,hI,W,hW,h⟩ := mem_prod_iff.mp hA
  obtain ⟨N,hN⟩ := eventually_atTop.1 hI
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hW
  exact ⟨R,hr,N,δ,hδ,fun n hn u hu => hH (show A (n,u) from h ⟨hN n hn,hd hu⟩) hR⟩

end LeanLibrary.MarkedProjection
