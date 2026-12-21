module

public import LeanLibrary.ComplexDynamics.MonotoneExpansion.Defs

public section

namespace LeanLibrary.MonotoneExpansion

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
open LeanLibrary.RayKernel
open LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm
open LeanLibrary.KernelEdges
open LeanLibrary.RayReciprocity
open LeanLibrary.SemicircleLift
open LeanLibrary.DoublingGaps
open LeanLibrary.SingleCycle
open LeanLibrary.FixedRayCycle
open LeanLibrary.PrimaryPortrait
open LeanLibrary.CyclicOrder

theorem bounded_order_limit {a : ℕ → ℝ} (hb : ∀ n, 0 ≤ a n ∧ a n < 2*Real.pi)
    (hm : Monotone a ∨ Antitone a) :
    ∃ r : ℝ, Tendsto a atTop (𝓝 r) := by
  -- BEGIN PROOF
  rcases hm with ha | ha
  · exact ⟨⨆ n, a n, tendsto_atTop_ciSup ha ⟨2 * Real.pi, by
      rintro _ ⟨n, rfl⟩
      exact (hb n).2.le⟩⟩
  · exact ⟨⨅ n, a n, tendsto_atTop_ciInf ha ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact (hb n).1⟩⟩
  -- END PROOF

end LeanLibrary.MonotoneExpansion
