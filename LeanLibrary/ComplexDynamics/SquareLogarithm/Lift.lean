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

theorem square_lift {K : unitInterval × unitInterval → ℂ} (hc : Continuous K)
    (hn : ∀ p, K p ≠ 0) (ha : ∀ t, K (0,t) = 1) :
    ∃ L : unitInterval × unitInterval → ℂ, Continuous L ∧
      (∀ p, Complex.exp (L p) = K p) ∧ ∀ t, L (0,t) = 0 := by
  -- BEGIN PROOF
  let E : ℂ → {z : ℂ // z ≠ 0} := fun z => ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  let Q : C(unitInterval × unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨K p, hn p⟩, hc.subtype_mk hn⟩
  let f : C(unitInterval, ℂ) := ⟨fun _ => 0, continuous_const⟩
  have hstart (t : unitInterval) : Q (0, t) = E (f t) := by
    apply Subtype.ext
    change K (0, t) = Complex.exp 0
    rw [ha, Complex.exp_zero]
  have hcov : IsCoveringMap E := Complex.isCoveringMap_exp
  let L := hcov.liftHomotopy Q f hstart
  refine ⟨L, L.continuous, fun p => ?_, fun t => ?_⟩
  · exact congrArg Subtype.val (congrFun (hcov.liftHomotopy_lifts Q f hstart) p)
  · exact hcov.liftHomotopy_zero Q f hstart t
  -- END PROOF

end LeanLibrary.SquareLogarithm
