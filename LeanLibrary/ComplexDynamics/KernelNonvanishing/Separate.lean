module

public import LeanLibrary.ComplexDynamics.KernelNonvanishing.Defs

public section

namespace LeanLibrary.KernelNonvanishing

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

theorem value_separation {g : ℂ → ℂ} {c u v x y : ℂ} (h : RayEnd c g u x) (k : RayEnd c g v y)
    (huv : u ≠ v) (hxy : x ≠ y)
    (hu : closedValue g u x 1 = x) (hv : closedValue g v y 1 = y)
    {s t : unitInterval} (hs : s ≠ 0) (ht : t ≠ 0)
    (ha : s ≠ 1 → radiusArg u s ∈ puncturedBall ∧
      closedValue g u x s = externalPoint g (radiusArg u s) ∧ closedValue g u x s ∈ outside c)
    (hb : t ≠ 1 → radiusArg v t ∈ puncturedBall ∧
      closedValue g v y t = externalPoint g (radiusArg v t) ∧ closedValue g v y t ∈ outside c) :
    closedValue g u x s ≠ closedValue g v y t := by
  -- BEGIN PROOF
  intro he
  by_cases hs1 : s = 1
  · subst s
    rw [hu] at he
    by_cases ht1 : t = 1
    · subst t
      exact hxy (he.trans hv)
    · exact (outside_iff.mp (hb ht1).2.2) (he ▸ end_inside h)
  · by_cases ht1 : t = 1
    · subst t
      rw [hv] at he
      exact (outside_iff.mp (ha hs1).2.2) (he.symm ▸ end_inside k)
    · obtain ⟨hsMem, hsValue, _⟩ := ha hs1
      obtain ⟨htMem, htValue, _⟩ := hb ht1
      rw [hsValue, htValue] at he
      have heArg := h.chart.bijective.injOn hsMem htMem he
      exact hs (radius_distinct h.unit k.unit huv heArg.symm).1
  -- END PROOF

end LeanLibrary.KernelNonvanishing
