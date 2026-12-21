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

theorem satellite_exact {p q : ℕ} {c x : ℂ} (hp : 0 < p) (hq : 1 < q)
    (hm : minimalPeriod (quadraticMap c) x = p) (hr : IsPrimitiveRoot (value p (c,x)) q)
    (ht : Dynamics.HasParabolicPetalNumber ((quadraticMap c)^[p*q]) x q)
    (he : ∀ g b, Parametrizes c x p (value p (c,x)) g b →
      ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), minimalPeriod (quadraticMap (radialParameter c (value p (c,x)) g t))
        (radialMark (value p (c,x)) b t) = p) : ExactApproach (p*q) q p c x := by
  -- BEGIN PROOF
  obtain ⟨g, b, hg⟩ := parent_mark hp hq hm rfl hr
  obtain ⟨G, J, hG, hk⟩ := regular_child hp hq hm rfl hr
  have hf := branch_parametrizes hg
  have hd := branch_ratio hp hq hm rfl hr hf hG
  have hv := child_rate (F := fun w => c + g w) (l := value p (c, x)) hk (coordinate_product hk) hd
  obtain ⟨h0, h1, hEq⟩ := child_composition (F := fun w => c + g w) (l := value p (c, x))
    hf.analytic hk (match_value (F := fun w => c + g w) (l := value p (c, x)) hf hG) hv
  obtain ⟨hlim, hi⟩ := child_inward hq h0 h1
  have hs := radial_return hp (Nat.zero_lt_of_lt hq) hr hg
  exact ⟨_, _, ⟨hs, ht, enter_via_inverse hs.positive hG hlim hi hEq⟩, he g b hg⟩
  -- END PROOF

end LeanLibrary.ExactApproach
