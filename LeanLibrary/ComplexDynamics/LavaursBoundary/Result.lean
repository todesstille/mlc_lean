module

public import LeanLibrary.ComplexDynamics.LavaursBoundary.Infinity

/-! LavaursBoundary — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LavaursBoundary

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

def edge := {w : ℂ | 0 ≤ w.re}

theorem included : half ⊆ edge := fun z hz => (show 0 < z.re from hz).le

theorem approach (w : ℂ) : Tendsto (fun r : ℝ => w + r) (𝓝[>] 0) (𝓝 w) := by
  have hh := (continuous_ofReal.tendsto 0).const_add w
  simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) hh

theorem approach_half (hw : w ∈ edge) :
    Tendsto (fun r : ℝ => w + r) (𝓝[>] 0) (𝓝[half] w) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨approach _,?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  show 0 < (w+r).re
  rw [add_re,ofReal_re]
  exact add_pos_of_nonneg_of_pos hw hr

theorem edge_closure : edge ⊆ closure half :=
  fun _ hw => mem_closure_of_tendsto (approach _)
    (tendsto_nhdsWithin_iff.mp (approach_half hw)).2

structure Extension (F : ℂ → ℂ) (x : ℂ) : Prop where
  regular : ContinuousOn (extendFrom half F) edge
  same : EqOn (extendFrom half F) F half
  finite : ∀ w ∈ edge, Tendsto F (𝓝[half] w) (𝓝 (extendFrom half F w))
  far : ∀ a : ℝ, 0 < a → ∃ B, 0 < B ∧ ∀ z ∈ edge, B < ‖z‖ →
    dist (extendFrom half F z) x < a

theorem extend_chart (H : Profile d u θ k t 0 F) (hs : Sheet t k F) :
    ∃ x, Extension F x := by
  have hl (w : ℂ) (hw : w ∈ edge) : ∃ z, Tendsto F (𝓝[half] w) (𝓝 z) := by
    rcases (show 0 ≤ w.re from hw).eq_or_lt with he|he
    · exact finite_limit H hs he.symm
    exact ⟨F w,H.analytic.continuousOn w he⟩
  obtain ⟨x,hx⟩ := (radial_limits H hs 0).2
  have hx' : Tendsto (fun r : ℝ => F (r:ℂ)) atTop (𝓝 x) := by simpa [xy] using hx
  refine ⟨x,continuousOn_extendFrom edge_closure hl,extendFrom_extends H.analytic.continuousOn,
    fun _ hw => tendsto_extendFrom (hl _ hw),fun a ha => ?_⟩
  obtain ⟨B,hB,h⟩ := far H hs hx' (half_pos ha)
  refine ⟨B,hB,fun w hw h' => ?_⟩
  have := mem_closure_iff_nhdsWithin_neBot.mp (edge_closure hw)
  have he := (tendsto_extendFrom (hl w hw)).dist (tendsto_const_nhds (x := x))
  apply lt_of_le_of_lt (le_of_tendsto he ?_) (half_lt_self ha)
  filter_upwards [self_mem_nhdsWithin,
    (continuous_norm.continuousAt.eventually (lt_mem_nhds h')).filter_mono nhdsWithin_le_nhds]
    with z hz hz'
  exact (h z hz hz').le

end LeanLibrary.LavaursBoundary
