module

public import LeanLibrary.ComplexDynamics.PrimaryLimbPortrait.Nontrivial
public import LeanLibrary.ComplexDynamics.PrimaryLimbPortrait.PairRoot
public import LeanLibrary.ComplexDynamics.PrimaryLimbPortrait.CardioidLimit
public import LeanLibrary.ComplexDynamics.PrimaryLimbPortrait.ComponentOutside
public import LeanLibrary.ComplexDynamics.PrimaryLimbPortrait.WholeLimb
public import LeanLibrary.ComplexDynamics.PrimaryLimbPortrait.FirstWitness
public import LeanLibrary.ComplexDynamics.PrimaryLimbPortrait.Extend

public section
noncomputable section

namespace LeanLibrary.PrimaryLimbPortrait

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalEscape LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.CanonicalRays LeanLibrary.RayPersistence LeanLibrary.RayExceptions LeanLibrary.ConstantPortrait
open LeanLibrary.DividingFixedPoint LeanLibrary.RootRaySpecialization LeanLibrary.CardioidPortrait
open LeanLibrary.PrimaryRayPeriod LeanLibrary.FixedRayCycle LeanLibrary.FullPrimaryPortrait
open LeanLibrary.ChildRayPortrait LeanLibrary.MarkedRayTransport LeanLibrary.ParabolicLanding
open LeanLibrary.FixedPointAccess LeanLibrary.AnalyticLanding LeanLibrary.PeriodicDirections
open LeanLibrary.FixedPairUniqueness
open LeanLibrary.FixedPairClopen
open LeanLibrary.PrimaryComponent LeanLibrary.UnitFractionOrbit LeanLibrary.SignedRayPortrait LeanLibrary.LiftedPortrait
open LeanLibrary.SatelliteAttachment LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension

variable {S H : Set ℂ} {b c d x : ℂ} {p : ℕ}

theorem transport_outside (hs : IsPreconnected S) (hi : S ⊆ beyondCardioid)
    (hc : c ∈ S) (hd : d ∈ S) (hp : 1 < p) (hb : IsPrimitiveRoot b p)
    (hx : MatchesRoot b c x) : ∃! y, MatchesRoot b d y := by
  have hp' : 0 < p := by omega
  obtain ⟨u,hu,hk⟩ := root_access_witness hp' hb
  have he := fixed_pair_constant hs hi hp' hu.1 (nontrivial_direction hp hu) hc hd
  exact pair_matches (hi hd) hp' hb hu.1 hk (he.mp (initial_pair (hi hc).1 hx hk))

theorem component_in_limb (hp : 1 < p) (h : fullPortrait b p H) : H ⊆ limbThrough H := by
  apply component_limb h
  intro z hz
  exact component_outside hp ((rooted_region h.1).2.2.1 hz) closed_cardioid_fixed

theorem limb_portrait (hp : 1 < p) (hb : IsPrimitiveRoot b p) (h : fullPortrait b p H)
    (hd : d ∈ limbThrough H) : ∃! y, MatchesRoot b d y := by
  obtain ⟨S,hs,hi,he,a,ha,z,hz⟩ := limb_witness h hd
  exact transport_outside hs hi ha he hp hb hz

theorem all_limb_angles (hp : 1 < p) (hb : IsPrimitiveRoot b p) {α : ℝ}
    (hs : signedPortrait b p α) (h : fullPortrait b p H) (hd : d ∈ limbThrough H) :
    ∃ y, MatchesRoot b d y ∧ ∀ θ : ℝ, landsAt d (direction θ) y ↔
      ∃ i : ℕ, i < p ∧ direction ((2:ℝ)^i * α) = direction θ := by
  obtain ⟨y,hy,_⟩ := limb_portrait hp hb h hd
  exact ⟨y,hy,read_matches hy hs⟩

end LeanLibrary.PrimaryLimbPortrait
