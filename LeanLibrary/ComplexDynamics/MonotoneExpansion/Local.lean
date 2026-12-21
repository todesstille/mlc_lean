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

theorem small_step {a b D : ℝ} (hs : angularStep D a b) (he : |b-D*a| < 2*Real.pi) :
    b = D*a := by
  -- BEGIN PROOF
  obtain ⟨k, hk⟩ := hs
  have hdiff : b - D * a = (k : ℝ) * (2 * Real.pi) := by linarith
  have hperiod : 0 < 2 * Real.pi := by positivity
  rw [hdiff, abs_mul, abs_of_pos hperiod] at he
  have hlt : |(k : ℝ)| < 1 :=
    lt_of_mul_lt_mul_right (by simpa only [one_mul] using he) hperiod.le
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hlt
  have hlo' : (-1 : ℤ) < k := by exact_mod_cast hlo
  have hhi' : k < (1 : ℤ) := by exact_mod_cast hhi
  have hk0 : k = 0 := by omega
  simpa [hk0] using hk
  -- END PROOF

end LeanLibrary.MonotoneExpansion
