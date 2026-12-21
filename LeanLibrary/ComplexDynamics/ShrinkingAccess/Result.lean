module

public import LeanLibrary.ComplexDynamics.ShrinkingAccess.Finite

/-! ShrinkingAccess — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ShrinkingAccess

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

def tip (p : ℤ) (n : ℕ) := mark (node p n)

theorem tip_one (p : ℤ) (n : ℕ) : imageLink p n 1 = tip p n := by
  rw [imageLink,comp_apply,link,arc_one]
  rfl

theorem tip_zero (p : ℤ) (n : ℕ) : imageLink p n 0 = tip p (n+1) :=
  (adjacent p n).symm.trans (tip_one _ _)

theorem tip_inside (hp : 0 < p) (n : ℕ) : ‖tip p n‖ < wall :=
  (tip_one p n) ▸ inside_wall hp n 1

theorem tip_free (hp : p ≠ 0) (n : ℕ) : tip p n ∉ post :=
  (tip_one p n) ▸ link_free hp n 1

theorem tip_back (hp : p ≠ 0) (n : ℕ) : full (tip p (n+1)) = tip p n := by
  rw [← tip_one,← tip_one,carries_link hp]

theorem tip_select (hp : 0 < p) (d : ℕ → ℕ) :
    ∃ c, ∃ v : ℕ → ℕ, StrictMono v ∧ Tendsto (fun n => tip p (d (v n))) atTop (𝓝 c) := by
  obtain ⟨c,_,v,hv,ht⟩ := (isCompact_closedBall (0:ℂ) wall).tendsto_subseq
    (x := fun n => tip p (d n)) (fun n => mem_closedBall_zero_iff.mpr (tip_inside hp _).le)
  exact ⟨c,v,hv,ht⟩

theorem diameters (hp : 0 < p) (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ u v : J, dist (imageLink p n u) (imageLink p n v) < r := by
  by_contra hn
  obtain ⟨e,he,hb⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨c,l,hl,ht⟩ := tip_select hp e
  have hh : Tendsto (fun n => imageLink p ((e ∘ l) n) 1) atTop (𝓝 c) :=
    ht.congr (fun _ => (tip_one _ _).symm)
  obtain ⟨n,h⟩ := (Metric.tendstoUniformlyOn_iff.mp
    (link_limit hp (he.tendsto_atTop.comp hl.tendsto_atTop) hh) _ (half_pos hr)).exists
  apply hb (l n)
  intro u v
  have hu : dist c (imageLink p (e (l n)) u) < r/2 := h u (mem_univ _)
  have hv : dist c (imageLink p (e (l n)) v) < r/2 := h v (mem_univ _)
  exact (dist_triangle_left _ _ c).trans_lt (by linarith)

theorem step (hp : 0 < p) (hr : 0 < r) :
    ∀ᶠ n in atTop, dist (tip p (n+1)) (tip p n) < r := by
  filter_upwards [diameters hp hr] with n hn
  rw [← tip_zero,← tip_one]
  exact hn 0 1

end LeanLibrary.ShrinkingAccess
