module

public import LeanLibrary.ComplexDynamics.LavaursBoundary.Span

/-! LavaursBoundary — Finite. -/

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

theorem radial_limits (H : Profile d u θ k t 0 F) (hs : Sheet t k F) (y : ℝ) :
    (∃ x, Tendsto (fun r => F (xy r y)) (𝓝[>] (0:ℝ)) (𝓝 x)) ∧
    (∃ z, Tendsto (fun r => F (xy r y)) atTop (𝓝 z)) := by
  let f (r : ℝ) := F (xy r y)
  constructor
  · apply (cauchy_iff_exists_le_nhds (l := map f (𝓝[>] 0))).mp
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun a ha => ?_⟩
    obtain ⟨B,hB,h⟩ := span H hs ha
    have hh : Ioo (0:ℝ) (1/B) ∈ 𝓝[>] (0:ℝ) :=
      Ioo_mem_nhdsGT (div_pos zero_lt_one (by linarith))
    refine ⟨f '' Ioo 0 (1/B),mem_map.mpr (mem_of_superset hh (subset_preimage_image _ _)),?_⟩
    rintro _ ⟨r,hr,rfl⟩ _ ⟨s,hq,rfl⟩
    exact h r s y hr.1 hq.1 (.inl ⟨hr.2,hq.2⟩)
  · apply (cauchy_iff_exists_le_nhds (l := map f atTop)).mp
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun a ha => ?_⟩
    obtain ⟨B,hB,h⟩ := span H hs ha
    refine ⟨f '' Ioi B,mem_map.mpr (mem_of_superset (Ioi_mem_atTop B)
      (subset_preimage_image _ _)),?_⟩
    rintro _ ⟨r,hr,rfl⟩ _ ⟨s,hq,rfl⟩
    have hb : 0 < B := by linarith
    exact h r s y (hb.trans hr) (hb.trans hq) (.inr (.inl ⟨hr,hq⟩))

theorem finite_limit (H : Profile d u θ k t 0 F) (hs : Sheet t k F) (hw : w.re = 0) :
    ∃ x, Tendsto F (𝓝[half] w) (𝓝 x) := by
  obtain ⟨x,hx⟩ := (radial_limits H hs w.im).1
  refine ⟨x,Metric.tendsto_nhds.mpr fun a ha => ?_⟩
  have ha' : 0 < a/3 := by positivity
  obtain ⟨B,hB,h⟩ := span H hs ha'
  have hb : 0 < 1 / B := div_pos zero_lt_one (by linarith)
  obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo (0:ℝ) (1/B)
    from Ioo_mem_nhdsGT hb).and (Metric.tendsto_nhds.mp hx _ ha')).exists
  have hf : ContinuousAt (fun z : ℂ => F (xy r z.im)) w :=
    (H.analytic _ (xy_half hr.1 _)).continuousAt.comp (f := fun z : ℂ => xy r z.im)
      (show ContinuousAt (fun z : ℂ => xy r z.im) w by unfold xy; fun_prop)
  have he : ∀ᶠ z : ℂ in 𝓝 w, z.re < 1/B :=
    continuous_re.continuousAt.eventually (gt_mem_nhds (by rw [hw]; exact hb))
  filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds,
    (Metric.tendsto_nhds.mp hf.tendsto _ ha').filter_mono nhdsWithin_le_nhds] with z hz hz' hd
  have h₀ := h z.re r z.im hz hr.1 (Or.inl ⟨hz',hr.2⟩)
  rw [show xy z.re z.im = z from re_add_im z] at h₀
  exact (dist_triangle4 _ _ _ _).trans_lt ((add_lt_add (add_lt_add h₀ hd) hr').trans_le
    (by linarith))

end LeanLibrary.LavaursBoundary
