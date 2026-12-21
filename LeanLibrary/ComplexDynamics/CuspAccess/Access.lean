module

public import LeanLibrary.ComplexDynamics.CuspAccess.Scales

/-! CuspAccess — Access. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CuspAccess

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

theorem unique_access (H : Primary d u t F) (ht : t.im = 0)
    (hw : w ∈ edge) (hn : w ≠ 0) : E F w ≠ 1/2 := by
  intro hh
  obtain ⟨δ,hδ,B,h⟩ := compact_region H
  obtain ⟨T,hT,hb⟩ := finite_scales (B := B) hn hδ
  have hc : ∀ᶠ z in 𝓝[half] w, ∀ j ∈ T, dist (F (2^j*z)) (1/2) < 1/24 := by
    refine hT.eventually_all.mpr fun j _ => ?_
    have he : Tendsto (fun z : ℂ => 2^j*z) (𝓝[half] w) (𝓝[half] (2^j*w)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul _,
        (show ∀ᶠ z in 𝓝[half] w, z ∈ half from self_mem_nhdsWithin).mono
          fun _ hz => scale_half hz _⟩
    have hl := (H.ends.1.finite _ (scale_edge hw j)).comp he
    rw [fixed_orbit H ht hw hh j] at hl
    exact Metric.tendsto_nhds.mp hl _ (by norm_num)
  have := mem_closure_iff_nhdsWithin_neBot.mp (edge_closure hw)
  obtain ⟨z,hz,hb',hc'⟩ := ((show ∀ᶠ z in 𝓝[half] w, z ∈ half from self_mem_nhdsWithin).and
    ((hb.filter_mono nhdsWithin_le_nhds).and hc)).exists
  obtain ⟨j,hj⟩ := departure H ht hz
  obtain ⟨ha,hb⟩ := h _ (scale_half hz j) hj
  exact hj.not_gt (hc' j (hb' j ha hb))

theorem orbit (H : Primary d u t F) (hw : w ∈ edge) (n : ℕ) :
    Q^[n] (E F w) = E F (2^n*w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',pow_succ',mul_assoc,ih]
    exact H.doubles_edge H.ends.1 (by simpa using scale_edge hw (n:ℤ))

theorem entire_edge (H : Primary d u t F) (ht : t.im = 0) (hw : w ∈ edge) (hn : w ≠ 0) :
    E F w ∈ basin := by
  have h (n : ℕ) : (2:ℂ)^n * w ∈ edge := by simpa using scale_edge hw (n:ℤ)
  refine IncomingBasin.basin_iff.mpr ⟨?_,Eventually.of_forall fun n => ?_⟩
  · have hh : Tendsto (fun n : ℕ => E F (2^n*w)) atTop (𝓝 (1/2)) := by
      apply Metric.tendsto_nhds.mpr
      intro a ha
      obtain ⟨B,_,hb⟩ := H.ends.1.far a ha
      have hv := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const
        (norm_pos_iff.mpr hn)
      filter_upwards [hv.eventually (eventually_gt_atTop B)] with n hi
      exact hb _ (h n) (by simpa [norm_mul,norm_pow] using hi)
    have hh' := hh.sub_const ((1:ℂ)/2)
    rw [sub_self] at hh'
    exact hh'.congr (fun n => by rw [centered,orbit H hw])
  · rw [centered,orbit H hw]
    exact sub_ne_zero.mpr (unique_access H ht (h n) (mul_ne_zero (by norm_num) hn))

end LeanLibrary.CuspAccess
