module

public import LeanLibrary.ComplexDynamics.FiniteExceptions.Defs

public section

namespace LeanLibrary.FiniteExceptions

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

theorem exceptions_finite {p : ℕ} (hp : 0 < p) (hr : ∀ n : ℕ, 0 < n → (rootParameters n).Finite) :
    (exceptionSet p).Finite := by
  -- BEGIN PROOF
  have hf : (⋃ n ∈ Icc 1 p, rootParameters n).Finite :=
    (Set.finite_Icc 1 p).biUnion fun n hn => hr n hn.1
  refine hf.subset ?_
  rintro c ⟨n, S, hn, hroot⟩
  have hn' : n ∈ Icc 1 p := ⟨Nat.pos_of_dvd_of_pos hn hp, Nat.le_of_dvd hp hn⟩
  exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hn', S, hroot⟩⟩
  -- END PROOF

end LeanLibrary.FiniteExceptions
