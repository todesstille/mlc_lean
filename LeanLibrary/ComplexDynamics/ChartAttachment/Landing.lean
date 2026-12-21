module

public import LeanLibrary.ComplexDynamics.PeriodicCharts.Result

/-! The endpoints and adjacent landing relation for successive periodic charts. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ChartAttachment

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

theorem real_half (hr : 0 < r) : (r:ℂ) ∈ half := by simpa [half] using hr

theorem real_edge (hr : 0 ≤ r) : (r:ℂ) ∈ edge := by simpa [edge] using hr

theorem zero_edge : (0:ℂ) ∈ edge := by simp [edge]

theorem real_limits : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] 0) (𝓝[half] 0) := by
  simpa using approach_half zero_edge

theorem to_cusp (ht : t.im = 0) (hp : p ≠ 0) (hk : 0 < k)
    (H : Profile d u (label d p) k t 0 F) :
    (lavaurs t)^[k] (E F 0) = 1/2 := by
  obtain ⟨_,hc⟩ := all_zero ht hp hk H
  obtain ⟨_,he⟩ := hc.extension
  have hn : (0:ℂ) ≠ off p := by simpa using real_ne hp 0
  have hd := (ready_open t k).2.continuousOn.continuousAt
    ((ready_open t k).1.mem_nhds (hc.domain 0 zero_edge hn))
  have hl := hd.tendsto.comp ((he.finite _ zero_edge).comp real_limits)
  have he' : Tendsto (fun r : ℝ => upperRay (1/4) 1 r) (𝓝[>] 0) (𝓝 ((lavaurs t)^[k] (E F 0))) := by
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hu := (parametrization ht hp hk H (real_half hr)).2 (real_half hr)
    rwa [output_real,zero_add] at hu
  have h₂ : Tendsto (fun r : ℝ => 2*r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (0:ℝ)) (continuous_id.tendsto 0)).const_mul 2
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos (by norm_num) hr
  apply fixed_cusp
  have hq : Continuous Q := by unfold quadraticMap; fun_prop
  refine tendsto_nhds_unique ((hq.tendsto _).comp he') ((he'.comp h₂).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hh : potential (1/4) 0 < r := by rw [zero_cusp]; exact hr
  simpa only [comp_apply,one_pow] using (upper_step (u := 1) norm_one hh).symm

theorem last (ht : t.im = 0) (hp : p ≠ 0) (hk : 0 < k)
    (H : Profile d u (label d p) k t 0 F) : ¬ready t (k+1) (E F 0) := by
  intro hi
  have hh := hi k (Nat.lt_succ_self _)
  rw [to_cusp ht hp hk H,← interior_basin] at hh
  exact CuspInterior.not_inside hh

end LeanLibrary.ChartAttachment
