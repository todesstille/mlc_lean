module

public import LeanLibrary.ComplexDynamics.LateralSigns.Defs

public section

namespace LeanLibrary.LateralSigns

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
open LeanLibrary.VanishingArgument
open LeanLibrary.RayLogCocycle
open LeanLibrary.ParabolicAngleSum LeanLibrary.PrimaryWake LeanLibrary.RepellingOrbitTips
open LeanLibrary.MovingDiskLog
open LeanLibrary.MovingRayTurn
open LeanLibrary.DistinctLandingDensity
open LeanLibrary.OrbitTurnSum
open LeanLibrary.BlockRotation
open LeanLibrary.TurnSign
open LeanLibrary.ParabolicRayPeriod
open LeanLibrary.ParabolicCriticalOrbit LeanLibrary.ParabolicLanding LeanLibrary.JuliaExpansion
open LeanLibrary.BoundaryParametrization LeanLibrary.SeparatedLanding LeanLibrary.PeriodicFiber LeanLibrary.FixedPointAccess
open LeanLibrary.PeriodicPointAccess
open LeanLibrary.ItineraryCriterion LeanLibrary.FiniteRayCuts LeanLibrary.FreeLanding
open LeanLibrary.ParameterRays LeanLibrary.PeriodicParameterLanding LeanLibrary.FreeRepulsion LeanLibrary.ParabolicRayLimit
open LeanLibrary.ParabolicAccessPeriod
open LeanLibrary.PrimitiveParameter
open LeanLibrary.CenterPolynomial
open LeanLibrary.CenterRootBijection
open LeanLibrary.WindowLogarithm
open LeanLibrary.LogSeparation
open LeanLibrary.ClosedParameters LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.PairComplement
open LeanLibrary.LocalSlit
open LeanLibrary.SlitRatio
open LeanLibrary.SlitConnectivity
open LeanLibrary.MandelbrotUniformization LeanLibrary.CriticalCoordinate
open LeanLibrary.PeriodicSeparation
open LeanLibrary.RegularPathGap
open LeanLibrary.FarParameter LeanLibrary.FarAsymptotic LeanLibrary.FarTipLimit LeanLibrary.FreePeriodicReturn LeanLibrary.FreeComponents
open LeanLibrary.TransverseAngles

theorem angular_im_sign {v : ℂ} {t : ℝ} (hv : ‖v‖ = 1) (ht : |t| < Real.pi) (hn : t ≠ 0) :
    0 < t * (v * angularRoot (across v t) v).im := by
  -- BEGIN PROOF
  let z := v * angularRoot (across v t) v
  have he : z ^ 2 = -(v ^ 2) / across v t := by
    simp only [z, mul_pow, angular_root_sq (across_unit hv t) hv, div_eq_mul_inv,
      mul_neg, neg_mul]
  have hsin : (z ^ 2).im = Real.sin t := he.symm ▸ crossing_sine hv t
  have hpos : 0 < t * Real.sin t := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact mul_pos_of_neg_of_neg h (Real.sin_neg_of_neg_of_neg_pi_lt h (abs_lt.mp ht).1)
    · exact mul_pos h (Real.sin_pos_of_pos_of_lt_pi h (abs_lt.mp ht).2)
  have hne : Real.sin t ≠ 0 := fun h => hpos.ne' (by rw [h, mul_zero])
  have hs : -(v ^ 2) / across v t ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inr (fun h => hne ((crossing_sine hv t).symm.trans h)))
  have hre : 0 < z.re := angular_root_positive hv hs
  have hprod : t * Real.sin t = (2 * z.re) * (t * z.im) := by
    rw [← hsin, pow_two, Complex.mul_im]
    ring
  exact (mul_pos_iff_of_pos_left (mul_pos (by norm_num : (0 : ℝ) < 2) hre)).mp
    (hprod ▸ hpos)
  -- END PROOF

end LeanLibrary.LateralSigns
