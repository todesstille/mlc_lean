module

public import LeanLibrary.ComplexDynamics.ChildRayPortrait.Result

@[expose] public section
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

def fullPortrait (b : ℂ) (p : ℕ) (S : Set ℂ) : Prop :=
  Rooted p (cardioidParam b) S ∧ S.Nonempty ∧
  ∀ c ∈ S, ∃! x, MatchesRoot b c x ∧ (fixedAccess c x).ncard = p

def signedComponent (b : ℂ) (p : ℕ) (a : ℝ) (S : Set ℂ) : Prop :=
  fullPortrait b p S ∧
  ∀ c ∈ S, ∃ x, MatchesRoot b c x ∧
    ∀ θ : ℝ, landsAt c (direction θ) x ↔
      ∃ i : ℕ, i < p ∧ direction ((2:ℝ)^i * a) = direction θ

end LeanLibrary.PrimaryComponent
