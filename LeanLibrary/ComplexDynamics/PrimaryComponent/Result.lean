module

public import LeanLibrary.ComplexDynamics.PrimaryComponent.Mark
public import LeanLibrary.ComplexDynamics.PrimaryComponent.Region
public import LeanLibrary.ComplexDynamics.PrimaryComponent.Whole
public import LeanLibrary.ComplexDynamics.PrimaryComponent.Angles
public import LeanLibrary.ComplexDynamics.PrimaryComponent.Project
public import LeanLibrary.ComplexDynamics.PrimaryComponent.Period

public section
noncomputable section

namespace LeanLibrary.PrimaryComponent

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion
open LeanLibrary.QuadraticSecants
open LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.ExternalLimits LeanLibrary.DynamicalRays
open LeanLibrary.ExteriorCollar
open LeanLibrary.UniformRayBand
open LeanLibrary.RayTailContraction
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.ClosedRay
open LeanLibrary.SeparatedLanding
open LeanLibrary.QuadraticRigidity LeanLibrary.ExternalCoordinate LeanLibrary.ExternalPotential
open LeanLibrary.BoundaryParametrization
open LeanLibrary.ExternalEscape LeanLibrary.FixedRayCycle
open LeanLibrary.CompactAccess
open LeanLibrary.PrimaryPortrait
open LeanLibrary.PeriodicFiber
open LeanLibrary.FullPrimaryPortrait LeanLibrary.SemicircleLift LeanLibrary.RayExceptions LeanLibrary.PrimaryRayPeriod
open LeanLibrary.FixedPointAccess
open LeanLibrary.HyperbolicComponents LeanLibrary.CanonicalRays
open LeanLibrary.RayPersistence
open LeanLibrary.HyperbolicLanding
open LeanLibrary.ClosedComponents LeanLibrary.HyperbolicBoundary LeanLibrary.ConstantPortrait
open LeanLibrary.DividingFixedPoint
open LeanLibrary.CardioidPortrait LeanLibrary.PeriodicLanding LeanLibrary.PeriodicDirections LeanLibrary.ParabolicAccess
open LeanLibrary.RootRaySpecialization
open LeanLibrary.SignedRayPortrait LeanLibrary.UnitFractionOrbit LeanLibrary.LiftedPortrait
open LeanLibrary.ChildRayPortrait
open LeanLibrary.BoundaryExtension LeanLibrary.SatelliteAttachment

variable {p : ℕ} {b : ℂ} {a : ℝ}

theorem unique_primary_component (hp : 1 < p) (hb : IsPrimitiveRoot b p) :
    ∃! S, fullPortrait b p S := by
  obtain ⟨S,hS,hu⟩ := satellite_root (by omega : 0 < p) (satellite_at_cardioid hp hb)
  exact ⟨S,whole_component hp hb hS (rooted_region hS),fun _ h => hu _ h.1⟩

theorem unique_signed_component (hp : 1 < p) (hb : IsPrimitiveRoot b p)
    (hs : signedPortrait b p a) : ∃! S, signedComponent b p a S := by
  obtain ⟨S,hS,hu⟩ := unique_primary_component hp hb
  exact ⟨S,whole_signed hS hs,fun _ h => hu _ h.1⟩

theorem signed_components (hp : 1 < p) :
    (∃! S, signedComponent (primaryMultiplier p) p (firstAngle p) S) ∧
    (∃! S, signedComponent (internalRotation (-(1/(p:ℝ)))) p (-firstAngle p) S) :=
  ⟨unique_signed_component hp (primitive_primary hp) (positive_portrait hp),
   unique_signed_component hp (negative_order hp) (negative_portrait hp)⟩

end LeanLibrary.PrimaryComponent
