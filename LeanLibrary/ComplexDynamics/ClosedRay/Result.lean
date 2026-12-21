module

public import LeanLibrary.ComplexDynamics.ClosedRay.Radius
public import LeanLibrary.ComplexDynamics.ClosedRay.Endpoint
public import LeanLibrary.ComplexDynamics.ClosedRay.Inside
public import LeanLibrary.ComplexDynamics.ClosedRay.Tail
public import LeanLibrary.ComplexDynamics.ClosedRay.Formula
public import LeanLibrary.ComplexDynamics.ClosedRay.Limit
public import LeanLibrary.ComplexDynamics.ClosedRay.Extension
public import LeanLibrary.ComplexDynamics.ClosedRay.Update
public import LeanLibrary.ComplexDynamics.ClosedRay.Tip

public section
noncomputable section

namespace LeanLibrary.ClosedRay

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

variable {g : ℂ → ℂ} {c u x : ℂ}

theorem numerator_path (h : RayEnd c g u x) : Continuous (closedNumerator g u x) := by
  obtain ⟨_,he,ha⟩ := radius_ends u
  have ht := numerator_at_one h.landing radial_time_limit ha he
    (fun _ hs => ray_as_radius g u hs h.unit)
  exact numerator_extension h ha (fun _ hs => radius_inside hs (radius_norm h.unit _)) ht

end LeanLibrary.ClosedRay
