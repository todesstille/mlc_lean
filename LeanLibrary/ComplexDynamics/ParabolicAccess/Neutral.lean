module

public import LeanLibrary.ComplexDynamics.ParabolicAccess.Defs

public section

namespace LeanLibrary.ParabolicAccess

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

theorem neutral_is_fixed {c a x : ℂ} {p : ℕ} (hp : 0 < p) (ha : quadraticMap c a = a)
    (hd : deriv ((quadraticMap c)^[p]) a = 1) (hx : IsPeriodicPt (quadraticMap c) p x)
    (he : deriv ((quadraticMap c)^[p]) x = 1) : x = a := by
  -- BEGIN PROOF
  have hf : IsFixedPt (quadraticMap c) a := ha
  have hn : NeutralReturn p c x := ⟨hp, hx, by simp [LeanLibrary.HyperbolicComponents.value, he]⟩
  have hm : NeutralReturn p c a :=
    ⟨hp, hf.iterate p, by simp [LeanLibrary.HyperbolicComponents.value, hd]⟩
  obtain ⟨j, _, hj⟩ := same_neutral_orbit hn hm
  exact hj.trans (hf.iterate j)
  -- END PROOF

end LeanLibrary.ParabolicAccess
