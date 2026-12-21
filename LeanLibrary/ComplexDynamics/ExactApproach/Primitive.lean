module

public import LeanLibrary.ComplexDynamics.ExactApproach.Defs

public section

namespace LeanLibrary.ExactApproach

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
open LeanLibrary.CharacteristicPair
open LeanLibrary.WakePeriods

theorem primitive_exact {p : ℕ} {c x : ℂ} (hp : 0 < p)
    (hm : minimalPeriod (quadraticMap c) x = p) (hd : deriv ((quadraticMap c)^[p]) x = 1)
    (ht : Dynamics.HasParabolicPetalNumber ((quadraticMap c)^[p]) x 1)
    (he : ∀ g b, Parametrizes c x p 1 g b →
      ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), minimalPeriod (quadraticMap (radialParameter c 1 g t)) (radialMark 1 b t) = p) :
    ExactApproach p 1 p c x := by
  -- BEGIN PROOF
  obtain ⟨g, b, k, j, hf, hk, h0, hmirror, hj, _⟩ := primitive_splitting hp hm hd
  obtain ⟨hb, ha⟩ := mirror_derivative hk h0 hj (coordinate_product hk)
  obtain ⟨hlim, hi⟩ := negative_enters hb ha
  have hh := mirror_parameter hmirror hlim (mirror_coordinate hk h0)
  have hr := radial_return hp Nat.one_pos
    (show IsPrimitiveRoot (1 : ℂ) 1 from IsPrimitiveRoot.one) hf
  rw [Nat.mul_one] at hr
  exact ⟨_, _, ⟨hr, ht, mirror_locus hp (branch_parametrizes hf) hlim hi hh⟩, he g b hf⟩
  -- END PROOF

end LeanLibrary.ExactApproach
