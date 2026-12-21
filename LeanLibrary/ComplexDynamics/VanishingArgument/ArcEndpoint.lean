module

public import LeanLibrary.ComplexDynamics.VanishingArgument.Defs

public section

namespace LeanLibrary.VanishingArgument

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
open LeanLibrary.MonotoneExpansion
open LeanLibrary.OrderedReturn
open LeanLibrary.FullPrimaryPortrait
open LeanLibrary.DiskOmission LeanLibrary.RayTestDisk LeanLibrary.RayOmission LeanLibrary.MultiplierComparison
open LeanLibrary.FundamentalRayArc
open LeanLibrary.ParabolicRayArc

theorem arc_endpoint {D t : ℝ} {M : ℝ → ℂ} (hd : 1 ≤ D) (ht : 0 < t) (h0 : M t = 0)
    (he : ∀ f : ℝ → ℂ, ContinuousOn f (Icc t (D*t)) →
      (∀ s ∈ Icc t (D*t), Complex.exp (f s) = Complex.exp (M s)) →
      f t = M t → EqOn f M (Icc t (D*t)))
    (hf : ContinuousOn (fun s => Complex.log (Complex.exp (M s))) (Icc t (D*t)))
    (hi : ∀ s ∈ Icc t (D*t), Complex.exp (Complex.log (Complex.exp (M s))) = Complex.exp (M s)) :
    M (D*t) = Complex.log (Complex.exp (M (D*t))) := by
  -- BEGIN PROOF
  have hbase : Complex.log (Complex.exp (M t)) = M t := by
    rw [h0, Complex.exp_zero, Complex.log_one]
  have hle : t ≤ D * t := le_mul_of_one_le_left ht.le hd
  exact (he _ hf hi hbase (show D * t ∈ Icc t (D * t) from ⟨hle, le_rfl⟩)).symm
  -- END PROOF

end LeanLibrary.VanishingArgument
