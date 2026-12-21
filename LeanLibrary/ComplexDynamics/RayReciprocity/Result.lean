module

public import LeanLibrary.ComplexDynamics.RayReciprocity.Choose
public import LeanLibrary.ComplexDynamics.RayReciprocity.Top
public import LeanLibrary.ComplexDynamics.RayReciprocity.Right
public import LeanLibrary.ComplexDynamics.RayReciprocity.Corner
public import LeanLibrary.ComplexDynamics.RayReciprocity.Endpoint
public import LeanLibrary.ComplexDynamics.RayReciprocity.Rectangle

public section
noncomputable section

namespace LeanLibrary.RayReciprocity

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

variable {g : ℂ → ℂ} {c u v r s x y : ℂ}

theorem ray_log_path (h : RayEnd c g u x) (k : RayEnd c g v y) (hxy : x ≠ y) :
    PathLog (rayDifference g u x y) (rayLog g u x y) := by
  obtain ⟨L,hL⟩ := kernel_log h k hxy
  have ht := top_difference h k (different_directions h k hxy) hL
  unfold rayLog
  rw [path_branch_eq ht]
  exact ht

theorem reciprocity (h : RayEnd c g u x) (k : RayEnd c g v y) (hxy : x ≠ y) :
    turn g u x y - turn g v y x = angularGap u v := by
  obtain ⟨L,hL⟩ := kernel_log h k hxy
  have hn := different_directions h k hxy
  exact common_corner (L := L) (path_branch_eq (top_difference h k hn hL))
    (path_branch_eq (right_difference h k hn hL))

theorem four_directions (hu : RayEnd c g u x) (hv : RayEnd c g v x)
    (hr : RayEnd c g r y) (hs : RayEnd c g s y) (hxy : x ≠ y) :
    angularGap u r - angularGap u s - angularGap v r + angularGap v s = 0 :=
  angular_rectangle (reciprocity hu hr hxy) (reciprocity hu hs hxy)
    (reciprocity hv hr hxy) (reciprocity hv hs hxy)

end LeanLibrary.RayReciprocity
