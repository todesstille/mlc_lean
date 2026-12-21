module

public import LeanLibrary.ComplexDynamics.CharacteristicPair.Returns
public import LeanLibrary.ComplexDynamics.CharacteristicPair.Forward
public import LeanLibrary.ComplexDynamics.CharacteristicPair.Avoid
public import LeanLibrary.ComplexDynamics.CharacteristicPair.Last
public import LeanLibrary.ComplexDynamics.CharacteristicPair.Endpoints

public section
noncomputable section

namespace LeanLibrary.CharacteristicPair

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
open LeanLibrary.NeutralGap
open LeanLibrary.PeriodicSpacing LeanLibrary.PeriodicParameterPair

variable {m : ℕ} {a b : ℝ} {c x : ℂ}

theorem gap_of_least (hc : Parabolic (m+1) c) (hn : 1 < m+1)
    (h : LeastChord c x (m+1) a b) : CharacteristicGap c (seriesAt c) x a b m := by
  obtain ⟨hl,hr,hf⟩ := chord_returns h hc
  refine ⟨(least_pair h hc).pair,h.arc.lower,h.arc.upper,hl,hr,hf,?_,?_⟩
  · intro i _
    obtain ⟨y,hy,hu,hv⟩ := chord_images h hc i
    exact chord_excludes h hc hn hy hu hv
  · obtain ⟨y,hy,hu,hv⟩ := chord_images h hc m
    exact chord_shortest h hy hu hv

theorem characteristic_pair (hc : Parabolic (m+1) c) (hn : 1 < m+1) :
    ∃ x a b, LeastChord c x (m+1) a b ∧ b-a < 1/2 ∧
      CharacteristicGap c (seriesAt c) x a b m ∧ WakeData a b m c ∧
      parameterAccess c = {direction a,direction b} := by
  obtain ⟨x,a,b,h⟩ := least_chord hc hn
  have hg := gap_of_least hc hn h
  have hw := wake_at_parabolic hc h.time hg
  exact ⟨x,a,b,h,least_narrow h (least_pair h hc),hg,hw,wake_access_pair hc hn hg hw⟩

end LeanLibrary.CharacteristicPair
