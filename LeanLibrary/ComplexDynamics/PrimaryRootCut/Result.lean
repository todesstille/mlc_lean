module

public import LeanLibrary.ComplexDynamics.PrimaryRootCut.Closed
public import LeanLibrary.ComplexDynamics.PrimaryRootCut.Open
public import LeanLibrary.ComplexDynamics.PrimaryRootCut.Other
public import LeanLibrary.ComplexDynamics.PrimaryRootCut.Propagate
public import LeanLibrary.ComplexDynamics.PrimaryRootCut.In
public import LeanLibrary.ComplexDynamics.PrimaryRootCut.Implies
public import LeanLibrary.ComplexDynamics.PrimaryRootCut.Separated
public import LeanLibrary.ComplexDynamics.PrimaryRootCut.UniqueContact

public section
noncomputable section

namespace LeanLibrary.PrimaryRootCut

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
open LeanLibrary.PrimaryLimbPortrait
open LeanLibrary.ParabolicAccess LeanLibrary.PeriodicLanding
open LeanLibrary.CanonicalFixedMarks
open LeanLibrary.MarkedPrimaryLimb
open LeanLibrary.SemicircleLift LeanLibrary.ParabolicAngleSum LeanLibrary.ClosedRay LeanLibrary.PrimaryPortrait
open LeanLibrary.RootFromRay
open LeanLibrary.LimbPinching

variable {S H : Set ℂ} {b : ℂ} {p : ℕ}

theorem connected_limb (hp : 1 < p) (hb : IsPrimitiveRoot b p) (h : fullPortrait b p H)
    (hs : IsPreconnected S) (hi : S ⊆ mandelbrotSet)
    (hn : (S ∩ H).Nonempty) (hr : cardioidParam b ∉ S) : S ⊆ limbThrough H := by
  have hp' : 0 < p := by omega
  obtain ⟨v,hv,hk⟩ := root_access_witness hp' hb
  have hc := region_closed_except hp hb hv hk
  exact cut_limb hs hn (cut_propagates hs hi hr (region_includes hp hb h hk hn)
    (fun _ hz => region_open_in hp' hv.1 hz) (fun _ hz => region_complement hc hr hz))

theorem separates_cardioid (hp : 1 < p) (hb : IsPrimitiveRoot b p) (h : fullPortrait b p H)
    (hs : IsPreconnected S) (hi : S ⊆ mandelbrotSet)
    (hn : (S ∩ H).Nonempty) (hm : (S ∩ closure mainCardioid).Nonempty) :
    cardioidParam b ∈ S := by
  by_contra hr
  obtain ⟨z,hz,hz'⟩ := hm
  exact side_disjoint (connected_limb hp hb h hs hi hn hr hz) hz'

end LeanLibrary.PrimaryRootCut
