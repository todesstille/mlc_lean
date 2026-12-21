module

public import LeanLibrary.ComplexDynamics.ChildRayPortrait.UniformPair
public import LeanLibrary.ComplexDynamics.ChildRayPortrait.RootLimit
public import LeanLibrary.ComplexDynamics.ChildRayPortrait.LocusPair
public import LeanLibrary.ComplexDynamics.ChildRayPortrait.AccessEquality
public import LeanLibrary.ComplexDynamics.ChildRayPortrait.Unique
public import LeanLibrary.ComplexDynamics.ChildRayPortrait.Read
public import LeanLibrary.ComplexDynamics.ChildRayPortrait.Count

public section
noncomputable section

namespace LeanLibrary.ChildRayPortrait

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

variable {S : Set ℂ} {c b : ℂ} {p q : ℕ}

theorem matches_attachment (hs : IsPreconnected S) (hi : S ⊆ interior mandelbrotSet)
    (hc : c ∈ S) (hq : 1 < q) (hl : c ∈ locus q) (hb : ‖b‖ = 1)
    (hr : cardioidParam b ∈ closure S) :
    ∃ x, MatchesRoot b c x := by
  obtain ⟨u,n,hn,hu,he,ht⟩ := has_fixed_pair hq hl
  obtain ⟨hm,hf,hd,ha⟩ := pair_root_limit hb
  have ho := often_in_closure (hi.trans interior_subset) hr (uniform_pair hs hi hc hn hu.1 ht)
  have hk := specialize_pair hm hf hd hn hu.1 he ho
  obtain ⟨x,hx,hx',hg,h0⟩ := locus_pair hq hl hu.1.1 ht
  exact ⟨x,hx',hg,access_equality (interior_subset (hi hc)) (cardioid_limit hm).1
    hn hu.1 hx' hf h0 ha hx hk⟩

theorem child_portrait (hs : IsPreconnected S) (hi : S ⊆ interior mandelbrotSet)
    (hc : c ∈ S) (hq : 1 < q) (hl : c ∈ locus q) (hp : 0 < p) (hb : IsPrimitiveRoot b p)
    (hr : cardioidParam b ∈ closure S) :
    ∃! x, MatchesRoot b c x ∧ (fixedAccess c x).ncard = p := by
  obtain ⟨x,hx⟩ := matches_attachment hs hi hc hq hl (primitive_norm hp hb) hr
  obtain ⟨he,hn⟩ := count_matches hp hb hx
  exact ⟨x,⟨hx,he⟩,fun _ hy => matches_unique hy.1 hx hn⟩

end LeanLibrary.ChildRayPortrait
