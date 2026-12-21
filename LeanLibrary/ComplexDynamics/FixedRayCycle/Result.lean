module

public import LeanLibrary.ComplexDynamics.FixedRayCycle.Finite
public import LeanLibrary.ComplexDynamics.FixedRayCycle.Start
public import LeanLibrary.ComplexDynamics.FixedRayCycle.Forward
public import LeanLibrary.ComplexDynamics.FixedRayCycle.Onto
public import LeanLibrary.ComplexDynamics.FixedRayCycle.Iterate
public import LeanLibrary.ComplexDynamics.FixedRayCycle.Return
public import LeanLibrary.ComplexDynamics.FixedRayCycle.End
public import LeanLibrary.ComplexDynamics.FixedRayCycle.Union
public import LeanLibrary.ComplexDynamics.FixedRayCycle.Size

public section
noncomputable section

namespace LeanLibrary.FixedRayCycle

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

variable {g : ℂ → ℂ} {c x u v : ℂ} {p q : ℕ}

theorem one_cycle (hc : c ∈ mandelbrotSet) (hx : quadraticMap c x = x) (hn : x ≠ 0)
    (h : RayEnd c g u x) (k : RayEnd c g v x)
    (hp : 0 < p) (hu : periodicDirection p u) (hq : 0 < q) (hv : periodicDirection q v) :
    v ∈ angularOrbit p u := by
  have hm := orbit_forward hp hu
  have he := ordered_union hn (orbit_lands h hc hx p) (orbit_lands k hc hx q)
    hm (orbit_forward hq hv)
  obtain ⟨w,hw,hv'⟩ := invariant_intersection he (orbit_finite _ _) (orbit_finite _ _)
    ⟨u,orbit_start u hp⟩ ⟨v,orbit_start v hq⟩ (orbit_onto hp hu) (orbit_onto hq hv)
  obtain ⟨i,hi⟩ := return_from_orbit hv hv'
  exact hi ▸ invariant_iterate hm hw i

theorem all_periodic_access (hc : c ∈ mandelbrotSet) (hx : quadraticMap c x = x)
    (hn : x ≠ 0) (h : RayEnd c g u x) (hp : 0 < p) (hu : periodicDirection p u) :
    periodicAccess g x = angularOrbit p u := by
  apply Subset.antisymm
  · rintro w ⟨hl,q,hq,hw⟩
    exact one_cycle hc hx hn h ⟨h.chart,hw.1,hl⟩ hp hu hq hw
  · rintro _ ⟨i,hi,rfl⟩
    exact ⟨(orbit_lands h hc hx p _ ⟨i,hi,rfl⟩).landing,p,hp,iterated_direction hu i⟩

end LeanLibrary.FixedRayCycle
