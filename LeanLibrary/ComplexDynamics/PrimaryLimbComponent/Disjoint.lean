module

public import LeanLibrary.ComplexDynamics.PrimaryLimbComponent.Defs

public section

namespace LeanLibrary.PrimaryLimbComponent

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
open LeanLibrary.PrimaryRootCut

theorem disjoint_sides {H K : Set ℂ} {b d : ℂ}
    (hb : cardioidParam b ∈ closure mainCardioid) (hd : cardioidParam d ∈ closure mainCardioid)
    (hn : cardioidParam b ≠ cardioidParam d)
    (he : (limbThrough H ∩ limbThrough K).Nonempty → limbThrough H = limbThrough K)
    (hi : closure (limbThrough H) ∩ closure mainCardioid = {cardioidParam b})
    (hj : closure (limbThrough K) ∩ closure mainCardioid = {cardioidParam d}) :
    Disjoint (attachedSide b H) (attachedSide d K) := by
  -- BEGIN PROOF
  refine Set.disjoint_left.mpr fun z hzH hzK => ?_
  rcases mem_insert_iff.mp hzH with hzb | hzH
  · subst z
    rcases mem_insert_iff.mp hzK with hbd | hK
    · exact hn hbd
    · exact side_disjoint hK hb
  · rcases mem_insert_iff.mp hzK with hzd | hzK
    · subst z
      exact side_disjoint hzH hd
    · have hlimb := he ⟨z, hzH, hzK⟩
      rw [hlimb, hj] at hi
      have hmem : cardioidParam b ∈ ({cardioidParam d} : Set ℂ) := hi.symm ▸ mem_singleton _
      exact hn (mem_singleton_iff.mp hmem)
  -- END PROOF

end LeanLibrary.PrimaryLimbComponent
