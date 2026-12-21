module

public import LeanLibrary.ComplexDynamics.ExitAngle.Angle

/-! ExitAngle — Outgoing. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExitAngle

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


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

theorem outgoing (H : Profile d u θ k t h F) (hr : ready t k (F w))
    (hw : w ∈ half) (hθ : Tendsto (fun n => outAngle (d n) k (θ n)) atTop (𝓝 e))
    (ha : 0 < a) :
    (lavaurs t)^[k] (F a) = upperRay (1/4) e (h+a) := by
  have he : ‖e‖ = 1 := tendsto_nhds_unique hθ.norm
    (tendsto_const_nhds.congr fun i => (norm_angle (H.unit i) _ _).symm)
  have hi : (a:ℂ) ∈ half := by change 0 < (a:ℂ).re; rwa [ofReal_re]
  have hx := LavaursCapture.iterates H.times H.phases (H.point hi)
    (H.ready_all hw hr (le_refl k) _ hi)
  have hm := ray_limit (to_cusp H.times H.phases) hθ (H.critical.add_const a) he
    (by rw [zero_cusp]; exact add_pos_of_nonneg_of_pos H.nonnegative ha)
  exact tendsto_nhds_unique hx (hm.congr fun n => (real_step (H.unit n) ha).symm)

theorem angle_subseq (H : Profile d u θ k t h F) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ ∃ l : ℕ → ℕ, StrictMono l ∧
      Tendsto (fun n => outAngle (d (l n)) k (θ (l n))) atTop (𝓝 e) := by
  obtain ⟨e,he,l,hl,hh⟩ := (isCompact_sphere (0:ℂ) 1).tendsto_subseq
    (x := fun i => outAngle (d i) k (θ i)) (fun i =>
      mem_sphere_zero_iff_norm.mpr (norm_angle (H.unit _) _ _))
  exact ⟨e,mem_sphere_zero_iff_norm.mp he,l,hl,hh⟩

theorem subprofile {v' : ℕ → ℕ} (H : Profile d u θ k t h F) (hd : Tendsto v' atTop atTop) :
    Profile (d ∘ v') (u ∘ v') (θ ∘ v') k t h F := by
  refine ⟨H.times.comp hd,H.phases.comp hd,fun _ => H.unit _,H.critical.comp hd,
    H.analytic,?_⟩
  intro V hv x hx
  obtain ⟨A,ha,hA⟩ := H.limit V hv x hx
  exact ⟨A,ha,hd.eventually hA⟩

end LeanLibrary.ExitAngle
