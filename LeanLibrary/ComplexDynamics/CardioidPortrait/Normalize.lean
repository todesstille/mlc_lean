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

theorem zero_ray_tip {u : ℂ} (hu : ‖u‖ = 1) (hf : ExternalSeries 0 (fun _ => 1))
    (hl : Lands (fun _ => 1) u u⁻¹) : landsAt 0 u u⁻¹ := by
  -- BEGIN PROOF
  have h0 := mainCardioid_subset_mandelbrotSet zero_mem_mainCardioid
  have he := unique_rays hf (chosen_chart h0).toExternalSeries hu
  exact Tendsto.congr' (eventually_mem_nhdsWithin.mono fun _ ht => he ht) hl
  -- END PROOF

end LeanLibrary.CardioidPortrait
