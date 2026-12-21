module

public import LeanLibrary.ComplexDynamics.PrimaryPortrait.Injective
public import LeanLibrary.ComplexDynamics.PrimaryPortrait.Forward
public import LeanLibrary.ComplexDynamics.PrimaryPortrait.Cancel
public import LeanLibrary.ComplexDynamics.PrimaryPortrait.Period
public import LeanLibrary.ComplexDynamics.PrimaryPortrait.FiniteOrder
public import LeanLibrary.ComplexDynamics.PrimaryPortrait.Nonzero
public import LeanLibrary.ComplexDynamics.PrimaryPortrait.Rational

public section
noncomputable section

namespace LeanLibrary.PrimaryPortrait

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

variable {g : ℂ → ℂ} {c x b u : ℂ} {p : ℕ}

theorem rational_eq_periodic (hc : c ∈ mandelbrotSet) (h : ExteriorChart c g)
    (hx : quadraticMap c x = x) (hn : x ≠ 0) : rationalAccess g x = periodicAccess g x := by
  apply Subset.antisymm
  · rintro w ⟨hw,hl,hf⟩
    have hh : RayEnd c g w x := ⟨h,hw,hl⟩
    have hi := fun i j => square_on_access (end_iterate hc hx hh i) (end_iterate hc hx hh j) hn
    exact ⟨hl,repeat_to_period hw hf (fun _ _ he => strip_preperiod hi he)⟩
  · rintro w ⟨hl,m,hm,hw⟩
    exact ⟨hw.1,hl,period_to_order hm hw⟩

theorem primary_portrait (hp : 0 < p) (hb : IsPrimitiveRoot b p) :
    ∃ u, exactDirection p u ∧
      rationalAccess (seriesAt (cardioidParam b)) (b/2) = angularOrbit p u := by
  have hc := (cardioid_limit (cardioid_boundary (primitive_norm hp hb) cardioid_image)).1
  have hh := chosen_chart hc
  have hx := (cardioid_fixed b).1
  have hn := primary_nonzero hp hb
  obtain ⟨w,hw,_,hl⟩ := primary_ray_cycle hp hb
  have h0 := hl 0
  rw [show squareIter 0 w = w by simp [squareIter]] at h0
  exact ⟨w,hw,(rational_eq_periodic hc hh hx hn).trans
    (all_periodic_access hc hx hn ⟨hh,hw.1.1,h0⟩ hp hw.1)⟩

theorem primary_cardinality (hp : 0 < p) (hb : IsPrimitiveRoot b p) :
    (rationalAccess (seriesAt (cardioidParam b)) (b/2)).ncard = p := by
  obtain ⟨w,hw,he⟩ := primary_portrait hp hb
  rw [he,orbit_size hw]

end LeanLibrary.PrimaryPortrait
