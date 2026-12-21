module

public import LeanLibrary.ComplexDynamics.RayKernel.Defs

public section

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

theorem kernel_at_corner {g : ℂ → ℂ} {c u v x y : ℂ} (h : RayEnd c g u x) (k : RayEnd c g v y)
    (hl : Tendsto (fun p : ℂ × ℂ => diffKernel p.1 p.2 (g p.1) (g p.2))
      (𝓝 ((0,0) : ℂ × ℂ)) (𝓝 1))
    (ha : ∀ᶠ s in 𝓝 (0 : unitInterval), closedNumerator g u x s = g (radiusArg u s))
    (hb : ∀ᶠ t in 𝓝 (0 : unitInterval), closedNumerator g v y t = g (radiusArg v t)) :
    ContinuousAt (rayKernel g u v x y) (0,0) := by
  -- BEGIN PROOF
  have hu := radius_ends u
  have hv := radius_ends v
  have harg₀ := (hu.2.2.comp continuous_fst).prodMk (hv.2.2.comp continuous_snd)
  have harg : Tendsto (fun p : unitInterval × unitInterval => (radiusArg u p.1, radiusArg v p.2))
      (𝓝 (0, 0)) (𝓝 ((0, 0) : ℂ × ℂ)) := by
    simpa only [Function.comp_apply, hu.1, hv.1] using harg₀.tendsto ((0, 0) : unitInterval × unitInterval)
  have hvalue : rayKernel g u v x y (0, 0) = 1 := by
    change diffKernel (radiusArg u 0) (radiusArg v 0)
      (closedNumerator g u x 0) (closedNumerator g v y 0) = 1
    rw [hu.1, hv.1, (numerator_values h).1, (numerator_values k).1]
    simp [diffKernel]
  rw [ContinuousAt, hvalue]
  refine (hl.comp harg).congr' ?_
  have hfst : Tendsto (Prod.fst : unitInterval × unitInterval → unitInterval) (𝓝 (0, 0)) (𝓝 0) :=
    continuous_fst.tendsto (0, 0)
  have hsnd : Tendsto (Prod.snd : unitInterval × unitInterval → unitInterval) (𝓝 (0, 0)) (𝓝 0) :=
    continuous_snd.tendsto (0, 0)
  filter_upwards [hfst.eventually ha, hsnd.eventually hb] with p hp hq
  simp only [Function.comp_apply, rayKernel, hp, hq]
  -- END PROOF

end LeanLibrary.RayKernel
