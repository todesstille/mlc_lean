module

public import LeanLibrary.ComplexDynamics.PeriodicWindow.Scale

/-! PeriodicWindow — Selected. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodicWindow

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

theorem selected (ht : t.im = 0) (hp : p ≠ 0) (hk : 0 < k)
    (H : Profile d u (label d p) k t 0 F) (G' : Profile d u (label d p) (k+1) t 0 G)
    (hS : Limit (SuccessiveCharts.join d u (label d p) k) S)
    (ho : IsOpen D) (ha : 0 < a) (ha' : a ≤ 2) (hb : 1 ≤ b)
    (hi : initialSlice F b ⊆ D) (hj : finalSlice G (a/2) ⊆ D) :
    ∀ᶠ n in atTop, segment k p a b D (d n) (u n) := by
  obtain ⟨_,he⟩ := (all_zero ht hp hk H).2.extension
  have h₁ := on_segment (a := 1) (b := b) H ho zero_lt_one
    (fun r hr => hi ⟨r,⟨zero_le_one.trans hr.1,hr.2⟩,he.same (real_half (zero_lt_one.trans_le hr.1))⟩)
  have h₂ := on_segment (a := a/2) (b := 1) G' ho (half_pos ha)
    (fun r hr => hj ⟨r,hr.1,rfl⟩)
  have hm : S ⊆ D := by
    intro w hw
    rcases middle ht hp hk H G' hS hw with ⟨r,hr,rfl⟩|⟨r,hr,rfl⟩
    · exact hi ⟨r,⟨hr.1,hr.2.trans hb⟩,rfl⟩
    exact hj ⟨r,le_trans (by linarith : a/2 ≤ 1) hr,rfl⟩
  have h₃ := hS.outer.uniform (F := fun _ z => z ∈ D)
    (fun _ _ _ hz _ hv => hv.eventually (ho.mem_nhds (hm hz)))
  filter_upwards [G'.critical.eventually (gt_mem_nhds (half_pos ha)),h₁,h₂,h₃]
    with n hn hn₁ hn₂ hn₃
  exact covered ha hn hn₁ hn₂ hn₃

theorem physical (ht : t.im = 0) (hp : p ≠ 0) (hk : 0 < k)
    (H : Profile d u (label d p) k t 0 F) (G' : Profile d u (label d p) (k+1) t 0 G)
    (ho : IsOpen D) (ha : 0 < a) (ha' : a ≤ 2) (hb : 1 ≤ b)
    (hi : initialSlice F b ⊆ D) (hj : finalSlice G (a/2) ⊆ D) :
    ∀ᶠ n in atTop, segment k p a b D (d n) (u n) := by
  by_contra hn
  choose l hl hl' using frequently_atTop.mp (not_eventually.mp hn)
  have hd : Tendsto l atTop atTop := tendsto_atTop_mono hl tendsto_id
  obtain ⟨g,S,hg,hS⟩ := choose_interval (subprofile H hd)
  have he := selected ht hp hk (subprofile H (hd.comp hg)) (subprofile G' (hd.comp hg))
    hS ho ha ha' hb hi hj
  obtain ⟨i,hii⟩ := he.exists
  exact hl' (g i) hii

end LeanLibrary.PeriodicWindow
