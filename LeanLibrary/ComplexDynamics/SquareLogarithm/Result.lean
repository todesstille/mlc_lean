module

public import LeanLibrary.ComplexDynamics.SquareLogarithm.Unique
public import LeanLibrary.ComplexDynamics.SquareLogarithm.Lift
public import LeanLibrary.ComplexDynamics.SquareLogarithm.Base
public import LeanLibrary.ComplexDynamics.SquareLogarithm.Top
public import LeanLibrary.ComplexDynamics.SquareLogarithm.Right
public import LeanLibrary.ComplexDynamics.SquareLogarithm.Sum
public import LeanLibrary.ComplexDynamics.SquareLogarithm.Congruence

public section
noncomputable section

namespace LeanLibrary.SquareLogarithm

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

variable {g : ℂ → ℂ} {c u v x y : ℂ}

theorem kernel_log (h : RayEnd c g u x) (k : RayEnd c g v y) (hxy : x ≠ y) :
    ∃ L, SquareLog (rayKernel g u v x y) L := by
  obtain ⟨ha,hb⟩ := ray_axes h k
  obtain ⟨L,hL,he,hs⟩ := square_lift (kernel_continuous h k (different_directions h k hxy))
    (kernel_nonzero h k hxy) ha
  exact ⟨L,hL,he,hs,lift_base hL he hs hb⟩

end LeanLibrary.SquareLogarithm
