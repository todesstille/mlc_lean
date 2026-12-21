module

public import LeanLibrary.ComplexDynamics.SquareLogarithm.Defs

public section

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

theorem lift_base {K L : unitInterval × unitInterval → ℂ}
    (hc : Continuous L) (he : ∀ p, Complex.exp (L p) = K p)
    (ha : ∀ t, L (0,t) = 0) (hb : ∀ s, K (s,0) = 1) :
    ∀ s, L (s,0) = 0 := by
  -- BEGIN PROOF
  have hl : Continuous (fun s : unitInterval => L (s, 0)) :=
    hc.comp (continuous_id.prodMk continuous_const)
  have heq (s t : unitInterval) : Complex.exp (L (s, 0)) = Complex.exp (L (t, 0)) := by
    rw [he, he, hb, hb]
  intro s
  exact (Complex.isCoveringMap_exp.const_of_comp hl (fun s t => Subtype.ext (heq s t)) s 0).trans
    (ha 0)
  -- END PROOF

end LeanLibrary.SquareLogarithm
