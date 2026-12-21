module

public import LeanLibrary.ComplexDynamics.TurnSign.Slide
public import LeanLibrary.ComplexDynamics.TurnSign.Positive
public import LeanLibrary.ComplexDynamics.TurnSign.Negative
public import LeanLibrary.ComplexDynamics.TurnSign.Propagate
public import LeanLibrary.ComplexDynamics.TurnSign.Long
public import LeanLibrary.ComplexDynamics.TurnSign.Opposite
public import LeanLibrary.ComplexDynamics.TurnSign.Chord

public section
noncomputable section

namespace LeanLibrary.TurnSign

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

variable {A : ℕ → ℝ} {n k : ℕ}

theorem positive_periods (h : TurnLaw A n) (hk : 0 < k)
    (h0 : 0 < blockTurn A 0 n) : 0 < blockTurn A 0 (n*k) :=
  positive_multiple (turn_positive h (fun i => slide_sum A i n)
    (fun _ _ => shift_positive) h0) hk

theorem turn_zero (h : TurnLaw A n) (hk : 0 < k)
    (hz : blockTurn A 0 (n*k) = 0) : blockTurn A 0 n = 0 := by
  rcases lt_trichotomy (blockTurn A 0 n) 0 with hl | he | hg
  · have hn := positive_periods (negative_turn h) hk (by rw [negate_block]; exact neg_pos.mpr hl)
    rw [negate_block,hz,neg_zero] at hn
    exact (lt_irrefl _ hn).elim
  · exact he
  · exact (ne_of_gt (positive_periods h hk hg) hz).elim

theorem cycle_law {g : ℂ → ℂ} {c x u : ℂ} (h : RayEnd c g u x)
    (hc : c ∈ mandelbrotSet) (hf : UnitTime c x n) :
    TurnLaw (cycleAngle g c x u) n :=
  ⟨turn_bound h hc hf,block_congruence h hc hf⟩

end LeanLibrary.TurnSign
