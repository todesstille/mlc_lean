module

public import LeanLibrary.ComplexDynamics.PrimaryRayPeriod.Defs

public section

namespace LeanLibrary.PrimaryRayPeriod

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

theorem cycle_injective {p : ℕ} {u : ℂ} (hu : exactDirection p u) :
    InjOn (fun i => squareIter i u) (Iio p) := by
  -- BEGIN PROOF
  have hlt {i j : ℕ} (hij : i < j) (hj : j < p)
      (he : squareIter i u = squareIter j u) : False := by
    have hki : p - i + i = p := by omega
    have hkj : p - i + j = (j - i) + p := by omega
    have he' := congrArg (squareIter (p - i)) he
    rw [← power_add u (p - i) i, ← power_add u (p - i) j, hki, hkj,
      power_add u (j - i) p, hu.1.2] at he'
    exact hu.2 (j - i) (by omega) (by omega) he'.symm
  intro i hi j hj he
  change i < p at hi
  change j < p at hj
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (hlt hij hj he).elim
  · exact hij
  · exact (hlt hij hi he.symm).elim
  -- END PROOF

end LeanLibrary.PrimaryRayPeriod
