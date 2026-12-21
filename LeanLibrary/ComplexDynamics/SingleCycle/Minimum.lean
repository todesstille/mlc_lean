module

public import LeanLibrary.ComplexDynamics.SingleCycle.Defs

public section

namespace LeanLibrary.SingleCycle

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

theorem minimal_pair {S T : Set ℂ} {A : ℂ → ℝ}
    (hf : (gaps A T S).Finite) (hne : (gaps A T S).Nonempty) :
    ∃ u ∈ T, ∃ v ∈ S, A u < A v ∧
      ∀ a ∈ T, ∀ b ∈ S, A a < A b → A v - A u ≤ A b - A a := by
  -- BEGIN PROOF
  obtain ⟨⟨u, v⟩, huv, hmin⟩ :=
    hf.isCompact.exists_isMinOn hne (hf.continuousOn (f := fun p => A p.2 - A p.1))
  refine ⟨u, huv.1, v, huv.2.1, huv.2.2, ?_⟩
  intro a ha b hb hab
  exact isMinOn_iff.mp hmin (a, b) ⟨ha, hb, hab⟩
  -- END PROOF

end LeanLibrary.SingleCycle
