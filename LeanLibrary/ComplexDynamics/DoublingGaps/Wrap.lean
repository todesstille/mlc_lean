module

public import LeanLibrary.ComplexDynamics.DoublingGaps.Defs

public section

namespace LeanLibrary.DoublingGaps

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

theorem wrapped_case {x y d : ℝ} {k : ℤ} (hx : x ≤ 0) (hy : 0 < y) (hd : d - x < Real.pi)
    (he : y = 2*x + (k : ℝ)*(2*Real.pi)) : 2*d < y := by
  -- BEGIN PROOF
  have hπ := Real.pi_pos
  have hk : 0 < (k : ℝ) := by
    by_contra! hkn
    have hm := mul_nonpos_of_nonpos_of_nonneg hkn (by positivity : 0 ≤ 2 * Real.pi)
    linarith
  have hk' : 0 < k := by exact_mod_cast hk
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  have hm := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * Real.pi)
  linarith
  -- END PROOF

end LeanLibrary.DoublingGaps
