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

theorem return_degree (c : ℂ) {p : ℕ} (hp : 0 < p) :
    (fixedPolynomial c p).natDegree = 2^p := by
  -- BEGIN PROOF
  have hd : ((quadraticPoly c).polyIterate p).natDegree = 2 ^ p := by
    rw [Polynomial.natDegree_polyIterate, natDegree_quadraticPoly]
  rw [fixedPolynomial, Polynomial.natDegree_sub_eq_left_of_natDegree_lt, hd]
  rw [Polynomial.natDegree_X, hd]
  exact one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hp.ne'
  -- END PROOF

end LeanLibrary.MultipleReturnRoot
