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

theorem inject_if_missed {c a : ℂ} {p : ℕ} (hc : c ∈ closure mainCardioid) (hp : 0 < p)
    (hl : ∀ u ∈ directions p, landsAt c u (landingPoint c u))
    (hm : ∀ u ∈ directions p, landingPoint c u ≠ a)
    (hn : ∀ x, IsPeriodicPt (quadraticMap c) p x → deriv ((quadraticMap c)^[p]) x = 1 → x = a) :
    InjOn (landingPoint c) (↑(directions p) : Set ℂ) := by
  -- BEGIN PROOF
  intro u hu v hv he
  by_contra hne
  have hpu := (mem_directions hp).mp hu
  have hpv := (mem_directions hp).mp hv
  have hlu := hl u hu
  have hlv : landsAt c v (landingPoint c u) := he.symm ▸ hl v hv
  have hf := periodic_end (cardioid_limit hc).1 hpu.1 hpu.2 hlu
  exact hm u hu (hn _ hf (pair_on_boundary hc hp hpu hpv hne hlu hlv))
  -- END PROOF

end LeanLibrary.ParabolicAccess
