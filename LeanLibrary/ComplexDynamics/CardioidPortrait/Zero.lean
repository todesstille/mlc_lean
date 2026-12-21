module

public import LeanLibrary.ComplexDynamics.CardioidPortrait.Defs

public section

namespace LeanLibrary.CardioidPortrait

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

theorem monomial_limit {u : ℂ} (hu : ‖u‖ = 1) : Lands (fun _ => 1) u u⁻¹ := by
  -- BEGIN PROOF
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hc : Continuous (radiusPoint u) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg))
  have hz : radiusPoint u 0 = u := by simp [radiusPoint]
  have hi : ContinuousAt (dynRay (fun _ => 1) u) 0 :=
    continuousAt_const.div hc.continuousAt (hz.trans_ne hu')
  change Tendsto (dynRay (fun _ => 1) u) (𝓝[>] (0 : ℝ)) (𝓝 u⁻¹)
  have hl := hi.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa only [dynRay, externalPoint, hz, one_div] using hl
  -- END PROOF

end LeanLibrary.CardioidPortrait
