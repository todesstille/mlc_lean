module

public import LeanLibrary.ComplexDynamics.PrimaryRayPeriod.Defs

public section

namespace LeanLibrary.PrimaryRayPeriod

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

theorem scale_tendsto (k : ℕ) :
    Tendsto (fun t : ℝ => t/2^k) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  -- BEGIN PROOF
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hcont : ContinuousAt (fun t : ℝ => t / 2 ^ k) 0 :=
      continuousAt_id.div_const _
    simpa only [zero_div] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · exact eventually_mem_nhdsWithin.mono fun t ht =>
      show 0 < t / 2 ^ k from div_pos ht (pow_pos (by norm_num) _)
  -- END PROOF

end LeanLibrary.PrimaryRayPeriod
