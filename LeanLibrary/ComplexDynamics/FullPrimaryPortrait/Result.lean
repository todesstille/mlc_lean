module

public import LeanLibrary.ComplexDynamics.FullPrimaryPortrait.AccessForward
public import LeanLibrary.ComplexDynamics.FullPrimaryPortrait.AccessOrdered
public import LeanLibrary.ComplexDynamics.FullPrimaryPortrait.EveryReturn
public import LeanLibrary.ComplexDynamics.FullPrimaryPortrait.UniqueOrbit
public import LeanLibrary.ComplexDynamics.FullPrimaryPortrait.PrimitiveWitness
public import LeanLibrary.ComplexDynamics.FullPrimaryPortrait.OrbitExhausts

public section
noncomputable section

namespace LeanLibrary.FullPrimaryPortrait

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

variable {g : ℂ → ℂ} {c x b u : ℂ} {p : ℕ}

theorem one_access_cycle (hc : c ∈ mandelbrotSet) (h : ExteriorChart c g)
    (hx : quadraticMap c x = x) (hn : x ≠ 0)
    (hp : 0 < p) (hu : periodicDirection p u) (hl : Lands g u x) :
    allAccess g x = angularOrbit p u := by
  have hm := access_forward hc h hx
  exact unique_orbit hc h hx hn hp hu hl (every_return (access_ordered h hn hm) hm hl hp hu)

theorem primary_full (hp : 0 < p) (hb : IsPrimitiveRoot b p) :
    ∃ u, exactDirection p u ∧
      allAccess (seriesAt (cardioidParam b)) (b/2) = angularOrbit p u := by
  obtain ⟨hc,hx,hn,w,hw,hl⟩ := primitive_witness hp hb
  exact ⟨w,hw,one_access_cycle hc (chosen_chart hc) hx hn hp hw.1 hl⟩

theorem primary_angles (hp : 0 < p) (hb : IsPrimitiveRoot b p) :
    (allAccess (seriesAt (cardioidParam b)) (b/2)).ncard = p ∧
    ∃ u, exactDirection p u ∧ ∀ θ : ℝ, landsAt (cardioidParam b) (direction θ) (b/2) ↔
      ∃ i : ℕ, i < p ∧ squareIter i u = direction θ := by
  obtain ⟨w,hw,he⟩ := primary_full hp hb
  have ho := orbit_exhausts hw he
  exact ⟨ho.1,w,hw,ho.2⟩

end LeanLibrary.FullPrimaryPortrait
