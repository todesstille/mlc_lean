module

public import LeanLibrary.ComplexDynamics.BlockRotation.One
public import LeanLibrary.ComplexDynamics.BlockRotation.Chain
public import LeanLibrary.ComplexDynamics.BlockRotation.Induction
public import LeanLibrary.ComplexDynamics.BlockRotation.Point
public import LeanLibrary.ComplexDynamics.BlockRotation.Imaginary
public import LeanLibrary.ComplexDynamics.BlockRotation.Subtract
public import LeanLibrary.ComplexDynamics.BlockRotation.Congruence

public section
noncomputable section

namespace LeanLibrary.BlockRotation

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

variable {g : ℂ → ℂ} {c x u : ℂ} {n : ℕ}

theorem block_unit (h : RayEnd c g u x) (hc : c ∈ mandelbrotSet)
    (hf : UnitTime c x n) (i : ℕ) :
    Complex.exp (blockLog g c x u i n) * squareIter i u = squareIter (i+n) u := by
  rw [block_product (single_exponential h hc (unit_regular hf)) (derivative_step c x),
    (unit_at_shift hf i).2,one_mul]

theorem block_congruence (h : RayEnd c g u x) (hc : c ∈ mandelbrotSet)
    (hf : UnitTime c x n) (i : ℕ) :
    ∃ k : ℤ, blockTurn (cycleAngle g c x u) i n =
      cycleAngle g c x u (i+n) - cycleAngle g c x u i + (k:ℝ)*(2*Real.pi) := by
  have hn := unit_regular hf
  have ha := single_exponential h hc hn i
  have hb := single_exponential h hc hn (i+n)
  rw [(unit_at_shift hf i).1] at hb
  have hu : squareIter i u ≠ 0 := norm_ne_zero_iff.mp (by rw [power_direction_norm h.unit i]; exact one_ne_zero)
  have he := subtract_exp (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (hn i)) hu
    (block_unit h hc hf i) ha hb
  rw [← block_im]
  exact im_congruent he

end LeanLibrary.BlockRotation
