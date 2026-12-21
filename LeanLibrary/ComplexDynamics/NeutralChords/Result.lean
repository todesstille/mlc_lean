module

public import LeanLibrary.ComplexDynamics.NeutralChords.Model
public import LeanLibrary.ComplexDynamics.NeutralChords.Satellite
public import LeanLibrary.ComplexDynamics.NeutralChords.Finite
public import LeanLibrary.ComplexDynamics.NeutralChords.Positive
public import LeanLibrary.ComplexDynamics.NeutralChords.Least
public import LeanLibrary.ComplexDynamics.NeutralChords.Shift

public section
noncomputable section

namespace LeanLibrary.NeutralChords

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath
open LeanLibrary.ReturnSecants
open LeanLibrary.UniformTimeJet
open LeanLibrary.ParabolicSpaceJet
open LeanLibrary.UniformPetalDrift
open LeanLibrary.DriftBarrier
open LeanLibrary.PetalBarrier
open LeanLibrary.MovingBarrier
open LeanLibrary.RayBarrier
open LeanLibrary.ArcBarrier
open LeanLibrary.BackwardHeight
open LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays LeanLibrary.CompactRayArc
open LeanLibrary.RayPersistence LeanLibrary.RayExceptions LeanLibrary.ExternalSeries
open LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalEscape LeanLibrary.ClosedRay
open LeanLibrary.PersistentSegment
open LeanLibrary.ParabolicRayMotion
open LeanLibrary.CharacteristicGap LeanLibrary.GapParameters LeanLibrary.GapComponent
open LeanLibrary.CommonParameterTip LeanLibrary.RepellingOrbitTips LeanLibrary.MarkedWake LeanLibrary.ClosedWake LeanLibrary.WakeBoundary
open LeanLibrary.ParameterRays LeanLibrary.RationalLanding LeanLibrary.ParabolicAccessPeriod
open LeanLibrary.ParabolicWake
open LeanLibrary.FullPrimaryPortrait LeanLibrary.PrimaryRayPeriod LeanLibrary.PrimitiveAccessPair
open LeanLibrary.PrimitiveDynamicAccess LeanLibrary.RoomSeparation LeanLibrary.RootAccess
open LeanLibrary.OrientedSectors LeanLibrary.MinimumArc LeanLibrary.PeriodicDirections
open LeanLibrary.RoomReturnOrder LeanLibrary.SectorDoubling LeanLibrary.PeriodicPointAccess

variable {n : ℕ} {c x : ℂ}

theorem parabolic_two_accesses (h : Parabolic n c) (hn : 1 < n) (hx : UnitTime c x n) :
    TwoAccess c x := by
  by_cases hm : minimalPeriod (quadraticMap c) x = n
  · exact primitive_dynamic_access hn c x hx hm
  · exact satellite_accesses h hx hm (parabolic_model h)

theorem least_chord (h : Parabolic n c) (hn : 1 < n) : ∃ x a b, LeastChord c x n a b := by
  obtain ⟨z,hz⟩ := unit_witness h
  have he := neutral_positive hz (parabolic_two_accesses h hn hz)
  obtain ⟨d,hd⟩ := (neutral_finite h).exists_isLeast he
  exact chord_of_minimum hd

end LeanLibrary.NeutralChords
