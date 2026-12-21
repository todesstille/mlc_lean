module

public import LeanLibrary.ComplexDynamics.RayKernel.Formula
public import LeanLibrary.ComplexDynamics.RayKernel.Axes
public import LeanLibrary.ComplexDynamics.RayKernel.Separated
public import LeanLibrary.ComplexDynamics.RayKernel.Local
public import LeanLibrary.ComplexDynamics.RayKernel.Estimate
public import LeanLibrary.ComplexDynamics.RayKernel.Near
public import LeanLibrary.ComplexDynamics.RayKernel.Limit
public import LeanLibrary.ComplexDynamics.RayKernel.Corner
public import LeanLibrary.ComplexDynamics.RayKernel.Regular

public section
noncomputable section

namespace LeanLibrary.RayKernel

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.BottcherUniqueness
open LeanLibrary.ExteriorStability
open LeanLibrary.CanonicalRays
open LeanLibrary.CompactRayArc
open LeanLibrary.RayBarrier
open LeanLibrary.RepellingBarrier
open LeanLibrary.PeriodicLanding LeanLibrary.RayReturn
open LeanLibrary.RayPersistence
open LeanLibrary.AnalyticLanding
open LeanLibrary.ParabolicRoots LeanLibrary.HyperbolicBoundary
open LeanLibrary.RayExceptions
open LeanLibrary.ConstantPortrait
open LeanLibrary.MilnorUniformization LeanLibrary.HyperbolicComponents
open LeanLibrary.FiniteExceptions
open LeanLibrary.CardioidPortrait
open LeanLibrary.PeriodicDirections
open LeanLibrary.MultipleReturnRoot
open LeanLibrary.ClosedComponents
open LeanLibrary.ParabolicAccess
open LeanLibrary.PrimaryRayPeriod
open LeanLibrary.ClosedRay

variable {g : ℂ → ℂ} {c u v x y : ℂ}

theorem kernel_origin (h : ExternalSeries c g) :
    Tendsto (fun p : ℂ × ℂ => diffKernel p.1 p.2 (g p.1) (g p.2))
      (𝓝 ((0,0) : ℂ × ℂ)) (𝓝 1) := by
  have ha := h.analytic 0 (by simp [unitBall])
  obtain ⟨C,hc,V,hv,hb⟩ := local_lipschitz ha
  apply kernel_limit ha h.normalized hc
  have hp : ∀ᶠ p in 𝓝 ((0,0) : ℂ × ℂ), p.1 ∈ V ∧ p.2 ∈ V :=
    by
      have hf : Tendsto Prod.fst (𝓝 ((0,0) : ℂ × ℂ)) (𝓝 (0 : ℂ)) := continuous_fst.tendsto _
      have hs : Tendsto Prod.snd (𝓝 ((0,0) : ℂ × ℂ)) (𝓝 (0 : ℂ)) := continuous_snd.tendsto _
      have ha' : ∀ᶠ p in 𝓝 ((0,0) : ℂ × ℂ), p.1 ∈ V := hf hv
      have hb' : ∀ᶠ p in 𝓝 ((0,0) : ℂ × ℂ), p.2 ∈ V := hs hv
      exact ha'.and hb'
  exact hp.mono (fun _ hw => kernel_estimate hc (hb _ hw.1 _ hw.2))

theorem kernel_continuous (h : RayEnd c g u x) (k : RayEnd c g v y) (hne : u ≠ v) :
    Continuous (rayKernel g u v x y) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨s,t⟩
  by_cases he : radiusArg v t = radiusArg u s
  · obtain ⟨rfl,rfl⟩ := radius_distinct h.unit k.unit hne he
    exact kernel_at_corner h k (kernel_origin h.chart.toExternalSeries)
      (numerator_near_zero _ _ _) (numerator_near_zero _ _ _)
  · exact kernel_off_corner h k _ he

end LeanLibrary.RayKernel
