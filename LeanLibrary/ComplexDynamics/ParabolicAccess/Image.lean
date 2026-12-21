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

theorem image_points {c a : ℂ} {p : ℕ} (hc : c ∈ mandelbrotSet) (hp : 0 < p)
    (hl : ∀ u ∈ directions p, landsAt c u (landingPoint c u))
    (hm : ∀ u ∈ directions p, landingPoint c u ≠ a) :
    ∀ x ∈ (directions p).image (landingPoint c), x ≠ a ∧ IsPeriodicPt (quadraticMap c) p x := by
  -- BEGIN PROOF
  intro x hx
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  have hperiod := (mem_directions hp).mp hu
  exact ⟨hm u hu, periodic_end hc hperiod.1 hperiod.2 (hl u hu)⟩
  -- END PROOF

end LeanLibrary.ParabolicAccess
