module

public import LeanLibrary.ComplexDynamics.PrimaryCubicUpper.Chart

/-! PrimaryCubicUpper — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrimaryCubicUpper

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
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior LeanLibrary.LeftRay
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport

open LeanLibrary.JointTransit LeanLibrary.IncomingBasin LeanLibrary.BasinTransit
open LeanLibrary.RealPassage LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit
open LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion
variable {d r : ℕ → ℕ} {u v : ℕ → ℂ} {w t s z : ℂ} {j : ℕ}

open LeanLibrary.MiddleIterates LeanLibrary.TransitWindow LeanLibrary.BottcherWindow LeanLibrary.HighPotential LeanLibrary.JuliaPassage

variable {d : ℕ → ℕ} {u : ℕ → ℂ} {ρ α : ℕ → ℝ} {t : ℂ}

open LeanLibrary.SmallAngularAccess LeanLibrary.LavaursCapture LeanLibrary.ExitAngle LeanLibrary.FirstExitChart

variable {q l : ℕ → ℕ} {m : ℕ}

open LeanLibrary.TransitFlip LeanLibrary.CuspChart LeanLibrary.JuliaLevels LeanLibrary.PathLimits LeanLibrary.LavaursBoundary

open LeanLibrary.PhaseTargets LeanLibrary.CuspMirror LeanLibrary.MirrorLine
open LeanLibrary.LogarithmicRotation LeanLibrary.PrimaryExitLimit
open LeanLibrary.HyperbolicComponents
open scoped ComplexConjugate
variable {B a : ℝ} {D p n : ℕ}
open LeanLibrary.CriticalShot LeanLibrary.LiftedFamily

open LeanLibrary.PrimaryPhaseBounds

open LeanLibrary.PrimaryPhaseBounds

/-- Both primary rays stay in a single bounded phase disk up to 4^(-q). -/
theorem offsets :
    ∃ B > (0:ℝ), ∀ᶠ p : ℕ in atTop,
      ∀ b ∈ ({firstAngle p,2 * firstAngle p} : Set ℝ),
      ∀ r ∈ Ioc 0 (1/4^p),
        parameterRay (direction b) r ∈ plane p '' ball (0:ℂ) B := by
  obtain ⟨D,_,ht⟩ := PrimaryRayTails.offsets one_pos
  obtain ⟨L,hL,h₀,h₁⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((sphere_free D 0).and (sphere_free D 1))).exists
  have hh : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hl := zero_lt_one.trans_le hh
  refine ⟨L,hl,?_⟩
  filter_upwards [ht,h₀,h₁,open_chart hl] with p ht' h₀' h₁' hc
  intro b hb r hr
  let a := ((2:ℝ)^(p*D))⁻¹
  have he : ∀ t ∈ Ioc 0 a, parameterRay (direction b) t ∈ plane p '' ball (0:ℂ) L :=
    fun t h => image_mono (ball_subset_ball hh) (ht' _ hb _ h)
  rcases le_total r a with h|h
  · exact he r ⟨hr.1,h⟩
  have ha : 0 < a := by unfold a;positivity
  have hm : ∀ t ∈ Icc a (1/4^p), ∀ z : ℂ, ‖z‖ = L → plane p z ≠ parameterRay (direction b) t := by
    rcases hb with rfl|hb
    · simpa only [labelAt,pow_zero,one_mul] using h₀'
    rw [mem_singleton_iff] at hb
    rw [hb]
    simpa only [labelAt,pow_one] using h₁'
  exact travel (direction_norm _) ha (h.trans hr.2) hc.1 hc.2
    (he a ⟨ha,le_rfl⟩) hm (show r ∈ Icc a (1/4^p) from ⟨h,hr.2⟩)

theorem low_rays :
    ∃ C > (0:ℝ), ∀ᶠ p : ℕ in atTop,
      ∀ b ∈ ({firstAngle p,2 * firstAngle p} : Set ℝ),
      ∀ r ∈ Ioc 0 (1/4^p),
        (p:ℝ)^3 * dist (parameterRay (direction b) r) (plane p 0) ≤ C := by
  obtain ⟨B,hB,h⟩ := offsets
  refine ⟨42*B,by positivity,?_⟩
  filter_upwards [h,MeridianArc.scale B] with p hp hs
  intro b hb r hr
  obtain ⟨z,hz,he⟩ := hp _ hb _ hr
  have hh := (mem_ball_zero_iff.mp hz).le
  rw [← he]
  refine (hs z 0 hh (by simpa using hB.le)).2.trans ?_
  rw [dist_zero_right]
  gcongr

/-- Uniform cubic upper radius of the closed primary 1/p-wake in the
Mandelbrot set, including the root and all boundary points. -/
theorem closed_primary :
    ∃ C > (0:ℝ), ∀ᶠ p : ℕ in atTop,
      ∀ c ∈ closedWake (firstAngle p) (2*firstAngle p) (plane p 0),
        (p:ℝ)^3 * dist c (plane p 0) ≤ C := by
  obtain ⟨B,hB,hw⟩ := TruncatedWake.witness one_pos
  obtain ⟨A,hA,h⟩ := low_rays
  have hc : B < B+A := lt_add_of_pos_right _ hA
  refine ⟨B+A,hB.trans hc,?_⟩
  filter_upwards [hw,h] with p hp hs
  intro c hc'
  by_contra! hbig
  obtain ⟨b,hb,r,hr,hr',hh,_⟩ := hp _ hc c hc' hbig
  exact hh.not_ge ((hs _ hb _ ⟨hr.1,hr'.le⟩).trans (le_add_of_nonneg_left hB.le))

theorem radius :
    ∃ C > (0:ℝ), ∀ p : ℕ, 1 < p →
      ∀ c ∈ closedWake (firstAngle p) (2*firstAngle p) (plane p 0),
        (p:ℝ)^3 * dist c (plane p 0) ≤ C := by
  obtain ⟨C,hC,hh⟩ := closed_primary
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  refine ⟨max C ((N:ℝ)^3 * diam mandelbrotSet),lt_max_of_lt_left hC,?_⟩
  intro p hp c hc
  rcases le_total N p with h|h
  · exact (hN _ h c hc).trans (le_max_left _ _)
  have he := LimbSheets.vertex_closed (TruncatedWake.primary hp)
  have hd := dist_le_diam_of_mem isCompact_mandelbrotSet.isBounded hc.1 he.1
  apply le_trans _ (le_max_right _ _)
  exact mul_le_mul (by gcongr) hd dist_nonneg (by positivity)

theorem diameter :
    ∃ C > (0:ℝ), ∀ p : ℕ, 1 < p →
      diam (closedWake (firstAngle p) (2*firstAngle p) (plane p 0)) < C/(p:ℝ)^3 := by
  obtain ⟨B,hB,h⟩ := radius
  refine ⟨2*B+1,by positivity,fun p hp => ?_⟩
  have hh : (0:ℝ) < (p:ℝ)^3 := by
    have : 0 < p := by omega
    positivity
  apply lt_of_le_of_lt (b := 2*B/(p:ℝ)^3) _ (div_lt_div_of_pos_right (lt_add_one _) hh)
  apply diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  rw [le_div_iff₀' hh]
  have ht := mul_le_mul_of_nonneg_left (dist_triangle_right x y (plane p 0)) hh.le
  linarith [h p hp x hx,h p hp y hy]

end LeanLibrary.PrimaryCubicUpper
