module

public import LeanLibrary.ComplexDynamics.OrderedReturn.DoubleOffset
public import LeanLibrary.ComplexDynamics.OrderedReturn.IterateOffset
public import LeanLibrary.ComplexDynamics.OrderedReturn.IterateOrder
public import LeanLibrary.ComplexDynamics.OrderedReturn.IncreasingOrbit
public import LeanLibrary.ComplexDynamics.OrderedReturn.DecreasingOrbit
public import LeanLibrary.ComplexDynamics.OrderedReturn.ExpandingTrajectory

public section
noncomputable section

namespace LeanLibrary.OrderedReturn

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

variable {S : Set ℂ} {A : ℂ → ℝ} {u v : ℂ} {p : ℕ}

theorem common_period (h : OrderedAngles S A) (hm : MapsTo (fun z : ℂ => z^2) S S)
    (hu : u ∈ S) (hv : v ∈ S) (hp : 0 < p) (hr : squareIter p u = u) :
    squareIter p v = v := by
  have ht : MapsTo (squareIter p) S S := fun _ hz => invariant_iterate hm hz p
  have hs : ∀ x ∈ S, ∀ y ∈ S, offset A u x < offset A u y →
      offset A u (squareIter p x) < offset A u (squareIter p y) := by
    intro x hx y hy hlt
    simpa only [hr] using iterate_order h hm hu hx hy hlt p
  have hd : 1 < (2:ℝ)^p := one_lt_pow₀ (by norm_num) hp.ne'
  have he : ∀ x ∈ S, angularStep (2^p) (offset A u x) (offset A u (squareIter p x)) := by
    intro x hx
    simpa only [hr] using iterate_offset hm (fun _ ha _ hb => double_offset h hm ha hb) hu hx p
  have hn := expanding_trajectory hd ht (fun _ hz => offset_bounds h hu hz) he hv
  apply offset_injective h hu (ht hv) hv
  rcases lt_trichotomy (offset A u (squareIter p v)) (offset A u v) with hl | heq | hg
  · exact (hn (.inr (decreasing_orbit ht hs hv hl))).elim
  · exact heq
  · exact (hn (.inl (increasing_orbit ht hs hv hg))).elim

end LeanLibrary.OrderedReturn
