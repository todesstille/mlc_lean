module

public import LeanLibrary.ComplexDynamics.OrderedReturn.Defs

public section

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

theorem increasing_orbit {S : Set ℂ} {F : ℂ → ℂ} {f : ℂ → ℝ} {v : ℂ} (hm : MapsTo F S S)
    (hs : ∀ x ∈ S, ∀ y ∈ S, f x < f y → f (F x) < f (F y))
    (hv : v ∈ S) (hlt : f v < f (F v)) : StrictMono (fun n : ℕ => f (F^[n] v)) := by
  -- BEGIN PROOF
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero => simpa only [iterate_zero_apply, Nat.zero_add, iterate_one] using hlt
  | succ n ih =>
    change f (F^[n + 1] v) < f (F^[n + 1 + 1] v)
    rw [iterate_succ_apply' F n, iterate_succ_apply' F (n + 1)]
    exact hs _ (hm.iterate n hv) _ (hm.iterate (n + 1) hv) ih
  -- END PROOF

end LeanLibrary.OrderedReturn
