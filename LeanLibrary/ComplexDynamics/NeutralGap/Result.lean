module

public import LeanLibrary.ComplexDynamics.NeutralGap.Partner
public import LeanLibrary.ComplexDynamics.NeutralGap.Lift
public import LeanLibrary.ComplexDynamics.NeutralGap.Nested
public import LeanLibrary.ComplexDynamics.NeutralGap.Shorter
public import LeanLibrary.ComplexDynamics.NeutralGap.Cut
public import LeanLibrary.ComplexDynamics.NeutralGap.Width

public section
noncomputable section

namespace LeanLibrary.NeutralGap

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
open LeanLibrary.NeutralChords
open LeanLibrary.RayOrder LeanLibrary.WindowFrontier LeanLibrary.GapParameters
open LeanLibrary.SectorCuts LeanLibrary.ClosedRay LeanLibrary.BoundaryHalves
open LeanLibrary.CriticalSide

theorem neutral_gap {n : ℕ} {a b t : ℝ} {c x y : ℂ}
    (hc : Parabolic n c) (hn : 1 < n) (h : LeastChord c x n a b)
    (hy : UnitTime c y n) (ht : t ∈ Ioo a b) : direction t ∉ allAccess (seriesAt c) y := by
  intro hu
  by_cases he : x = y
  · subst y
    exact arc_interior_empty h.arc ht hu
  obtain ⟨v,hv,hd⟩ := distinct_partner (parabolic_two_accesses hc hn hy) hu
  obtain ⟨s,hs,rfl,hsb⟩ := second_lift he h.arc.left h.arc.right hv
  have hp := (least_pair h hc).pair
  have ha := hp.left.chart
  have hi := nested_partner he hp.left hp.right ht hs hsb
    ⟨ha,hu.1,hu.2⟩ ⟨ha,hv.1,hv.2⟩
  exact shorter_neutral h hy ht hi (fun e => hd (congrArg LeanLibrary.DynamicalRays.direction e)) hu hv

end LeanLibrary.NeutralGap
