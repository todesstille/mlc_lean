module

public import LeanLibrary.ComplexDynamics.IncomingCompactness.Common

/-! IncomingCompactness — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.IncomingCompactness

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

theorem compact (hp : IsPreconnected S) (hb : S ⊆ basin)
    (hu : ∀ w ∈ S, ‖coord w‖ ≤ a) : closure S ⊆ basin := by
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  obtain ⟨k,hk,h⟩ := common_entry hp hx hb hu
  let R := 2*a + ‖recPos 0 k‖
  have he (z : ℂ) (hz : z ∈ S) : 1 ≤ R * ‖centered z k‖ := by
    have hu' := control (h z hz) hk
    have hr : ‖recPos z k‖ ≤ R := by
      unfold R
      have hh := norm_sub_norm_le (recPos z k) (recPos 0 k)
      unfold IncomingBasin.gap at hu'
      linarith [hu z hz]
    rw [recPos,norm_neg,norm_inv,← one_div] at hr
    exact (div_le_iff₀ (norm_pos_iff.mpr (avoids (hb hz) k))).mp hr
  intro z hz
  have h₀ : 1 ≤ R * ‖centered z k‖ :=
    closure_minimal (s := S) (t := {x | 1 ≤ R * ‖centered x k‖})
      (fun _ hw => he _ hw)
      (isClosed_le continuous_const (continuous_const.mul (continuous_centered k).norm)) hz
  have h₁ : centered z k ≠ 0 := by
    intro hh; norm_num [hh] at h₀
  have hc : ContinuousAt (fun w => recPos w k) z :=
    ((continuous_centered k).continuousAt.inv₀ h₁).neg
  have := mem_closure_iff_nhdsWithin_neBot.mp hz
  have hm : 4 ≤ (recPos z k).re :=
    ge_of_tendsto ((continuous_re.continuousAt.tendsto.comp hc).mono_left
      (nhdsWithin_le_nhds (s := S))) (Eventually.mono self_mem_nhdsWithin h)
  exact ⟨k,by linarith⟩

theorem path {f : ℝ → ℂ} (ha : 0 < a) (hc : ContinuousOn f (Ioc 0 a))
    (hi : MapsTo f (Ioc 0 a) basin) (hl : Tendsto f (𝓝[>] 0) (𝓝 z))
    (hh : ∀ r ∈ Ioc 0 a, ‖coord (f r)‖ ≤ b) : z ∈ basin := by
  have h := compact (a := b) (isPreconnected_Ioc.image _ hc) hi.image_subset
    (by rintro _ ⟨r,hr,rfl⟩; exact hh r hr)
  exact h (mem_closure_of_tendsto hl ((show ∀ᶠ r in 𝓝[>] 0, r ∈ Ioc 0 a from
    Ioc_mem_nhdsGT ha).mono fun _ hr => mem_image_of_mem f hr))

end LeanLibrary.IncomingCompactness
