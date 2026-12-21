module

public import LeanLibrary.ComplexDynamics.ParabolicAccess.Point
public import LeanLibrary.ComplexDynamics.ParabolicAccess.Neutral
public import LeanLibrary.ComplexDynamics.ParabolicAccess.Injection
public import LeanLibrary.ComplexDynamics.ParabolicAccess.Image
public import LeanLibrary.ComplexDynamics.ParabolicAccess.Size
public import LeanLibrary.ComplexDynamics.ParabolicAccess.Contradiction
public import LeanLibrary.ComplexDynamics.ParabolicAccess.Fixed

public section
noncomputable section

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

variable {p : ℕ} {c a u : ℂ}

theorem parabolic_access (hc : c ∈ closure mainCardioid) (hp : 0 < p)
    (ha : quadraticMap c a = a) (hd : deriv ((quadraticMap c)^[p]) a = 1) :
    ∃ u, periodicDirection p u ∧ landsAt c u a := by
  have hM := (cardioid_limit hc).1
  have hl := fun v (hv : v ∈ directions p) => lands_point hM hp ((mem_directions hp).mp hv)
  by_contra hn
  have hm : ∀ v ∈ directions p, landingPoint c v ≠ a := by
    intro v hv he
    exact hn ⟨v,(mem_directions hp).mp hv,he ▸ hl v hv⟩
  have hi := inject_if_missed hc hp hl hm (fun _ hx he => neutral_is_fixed hp ha hd hx he)
  exact too_many (image_card hp hi)
    (residual_count hp (fixed_iterate ha p) hd (image_points hM hp hl hm))

end LeanLibrary.ParabolicAccess
