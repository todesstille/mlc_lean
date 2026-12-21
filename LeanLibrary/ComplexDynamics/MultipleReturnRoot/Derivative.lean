module

public import LeanLibrary.ComplexDynamics.MultipleReturnRoot.Defs

public section

namespace LeanLibrary.MultipleReturnRoot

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

theorem return_derivative_eval {c a : ℂ} {p : ℕ}
    (he : ∀ z, (fixedPolynomial c p).eval z = (quadraticMap c)^[p] z - z)
    (hd : deriv ((quadraticMap c)^[p]) a = 1) :
    ((fixedPolynomial c p).derivative).eval a = 0 := by
  -- BEGIN PROOF
  have hf : HasDerivAt ((quadraticMap c)^[p]) 1 a :=
    hd ▸ (((differentiable_quadraticMap c).iterate p) a).hasDerivAt
  have hs : HasDerivAt (fun z => (quadraticMap c)^[p] z - z) 0 a := by
    rw [← sub_self (1 : ℂ)]
    exact hf.fun_sub (hasDerivAt_id a)
  rw [← Polynomial.deriv, funext he]
  exact hs.deriv
  -- END PROOF

end LeanLibrary.MultipleReturnRoot
