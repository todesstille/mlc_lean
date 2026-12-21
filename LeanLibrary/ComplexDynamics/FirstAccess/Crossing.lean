module

public import LeanLibrary.ComplexDynamics.PhysicalSeams.Result

/-! Selection of the parabolic puncture by the landing point at the primary roots. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FirstAccess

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

open LeanLibrary.CanonicalRayCharts LeanLibrary.RepellingAccess

open LeanLibrary.PeriodicAnchor LeanLibrary.AccessSide

open LeanLibrary.ShrinkingAccess LeanLibrary.HornContinuation LeanLibrary.HornCovering

variable {U : Set ℂ} {f : ℂ → ℂ}

open LeanLibrary.SeamLanding

open LeanLibrary.PhysicalSeams

/-- A landing outside the disk forces a last crossing before the first full
return interval. The test only uses the sphere, not an inverse branch. -/
theorem crossing {γ : ℝ → ℂ} {m : ℝ} (hm : 1 < m) (ha : 0 < a)
    (hc : ∀ t > 0, ContinuousOn γ (Ici t)) (hl : Tendsto γ (𝓝[>] 0) (𝓝 y))
    (hy : r < dist y x) (hi : ∀ t ∈ Icc a (m*a), dist (γ t) x < r) :
    ∃ t > 0, dist (γ t) x = r ∧ dist (γ (m*t)) x < r := by
  let g (t : ℝ) := dist (γ t) x
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), r < g t :=
    (hl.dist tendsto_const_nhds).eventually (lt_mem_nhds hy)
  obtain ⟨b,hb,hb₀,hb₁⟩ := (hh.and ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from
    self_mem_nhdsWithin).and ((gt_mem_nhds ha).filter_mono nhdsWithin_le_nhds))).exists
  have hgc (u) (h : 0 < u) : ContinuousOn g (Ici u) := by
    simpa only [g,dist_eq_norm,Pi.sub_apply] using ((hc u h).sub (continuousOn_const (c := x))).norm
  have hg : ContinuousOn g (Icc b (m*a)) := (hgc b hb₀).mono Icc_subset_Ici_self
  have hm' : a < m*a := lt_mul_of_one_lt_left ha hm
  let S := {t | t ∈ Icc b (m*a) ∧ r ≤ g t}
  have hs : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le continuousOn_const hg) (fun _ h => h.1)
  have he : b ∈ S := ⟨⟨le_rfl,(hb₁.trans hm').le⟩,hb.le⟩
  obtain ⟨t,ht,ht'⟩ := hs.exists_isMaxOn ⟨b,he⟩ (continuousOn_id : ContinuousOn id S)
  have ha' : t < a := lt_of_not_ge (fun ht₀ => ht.2.not_gt (hi t ⟨ht₀,ht.1.2⟩))
  have hlt : ∀ u, t < u → u ≤ m*a → g u < r := fun u hu hu' =>
    lt_of_not_ge fun h => hu.not_ge (ht' (show u ∈ S from ⟨⟨ht.1.1.trans hu.le,hu'⟩,h⟩))
  have ht₀ := hb₀.trans_le ht.1.1
  refine ⟨t,ht₀,?_,hlt _ (lt_mul_of_one_lt_left ht₀ hm)
    (mul_le_mul_of_nonneg_left ha'.le (by linarith))⟩
  apply le_antisymm _ ht.2
  by_contra! h
  have ht₁ := ha'.trans hm'
  have hg' : ContinuousAt g t := (hgc (b/2) (half_pos hb₀)).continuousAt
    (Ici_mem_nhds ((half_lt_self hb₀).trans_le ht.1.1))
  obtain ⟨u,hu,hu',hv⟩ := ((show ∀ᶠ u in 𝓝[>] t, t < u from self_mem_nhdsWithin).and
    (((gt_mem_nhds ht₁).filter_mono nhdsWithin_le_nhds).and
    ((hg'.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds))).exists
  exact hv.not_ge (hlt _ hu hu'.le).le

end LeanLibrary.FirstAccess
