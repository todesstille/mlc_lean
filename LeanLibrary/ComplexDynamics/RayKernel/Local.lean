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

theorem local_lipschitz {g : ℂ → ℂ} (ha : AnalyticAt ℂ g 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ V ∈ 𝓝 (0 : ℂ), ∀ z ∈ V, ∀ w ∈ V,
      ‖g w - g z‖ ≤ C * ‖w-z‖ := by
  -- BEGIN PROOF
  obtain ⟨K, V, hV, hK⟩ := ha.hasStrictFDerivAt.exists_lipschitzOnWith
  refine ⟨K, K.coe_nonneg, V, hV, fun z hz w hw => ?_⟩
  simpa only [dist_eq_norm] using hK.dist_le_mul w hw z hz
  -- END PROOF

end LeanLibrary.RayKernel
