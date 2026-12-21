module

public import LeanLibrary.ComplexDynamics.CuspChart.Ends

/-! CuspChart — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CuspChart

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

def offset (a : ℝ) : ℂ := -(a:ℂ) * (2 * Real.pi * I)

theorem offset_re (a : ℝ) : (offset a).re = 0 := by simp [offset,mul_re,mul_im]

theorem translated (a : ℝ) (hw : w ∈ half) : w - offset a ∈ half := by
  show 0 < (w - offset a).re
  rwa [sub_re,offset_re,sub_zero]

theorem rotate (a : ℝ) (n : ℕ) (u w : ℂ) :
    chart (plane n u) (direction (a * firstAngle (n+1))) (factor n 1) w =
      chart (plane n u) 1 (factor n 1) (w - FirstExitChart.displacement a n) := by
  unfold chart input
  rw [exact_angle,one_mul,← Complex.exp_add]
  congr 3
  ring

theorem translate (H : Profile d u (fun i => direction (a * firstAngle (d i+1))) 1 t 0 G)
    (H₀ : Primary d u t F) (hw : w ∈ half) : G w = F (w-offset a) := by
  have hm := H₀.moving (translated a hw) ((displaced H.times a).const_sub w)
  exact tendsto_nhds_unique (H.point hw) (hm.congr fun i => (rotate a (d i) (u i) w).symm)

theorem translate_closed (H : Profile d u (fun i => direction (a * firstAngle (d i+1))) 1 t 0 G)
    (H₀ : Primary d u t F) (hw : w ∈ edge) :
    extendFrom half G w = extendFrom half F (w-offset a) := by
  have hz : w-offset a ∈ edge := by
    show 0 ≤ (w-offset a).re
    rwa [sub_re,offset_re,sub_zero]
  have hv : Tendsto (fun z : ℂ => z-offset a) (𝓝[half] w) (𝓝[half] (w-offset a)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub_const _,
      (show ∀ᶠ z : ℂ in 𝓝[half] w, z ∈ half from self_mem_nhdsWithin).mono
        fun _ h => translated _ h⟩
  apply extendFrom_eq (edge_closure hw)
  refine ((H₀.ends.1.finite _ hz).comp hv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z h
  exact (translate H H₀ h).symm

theorem choice (H : Profile d u (fun i => direction (a * firstAngle (d i+1))) 1 t 0 G) :
    ∃ (l : ℕ → ℕ) (F : ℂ → ℂ), StrictMono l ∧ Primary (d ∘ l) (u ∘ l) t F ∧
      (∀ w ∈ half, G w = F (w-offset a)) ∧
      (∀ w ∈ edge, extendFrom half G w = extendFrom half F (w-offset a)) := by
  obtain ⟨l,F,hl,hf⟩ := BottcherWindow.extract (θ := fun _ => 1) H.times H.phases
    (fun _ => norm_one) H.critical
  have h := subprofile H hl.tendsto_atTop
  exact ⟨l,F,hl,hf,fun _ hw => translate (a := a) h hf hw,
    fun _ hw => translate_closed (a := a) h hf hw⟩

end LeanLibrary.CuspChart
