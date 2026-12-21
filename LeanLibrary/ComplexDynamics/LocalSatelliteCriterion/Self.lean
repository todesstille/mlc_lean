module

public import LeanLibrary.ComplexDynamics.LocalSatelliteCriterion.Defs

public section

namespace LeanLibrary.LocalSatelliteCriterion

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.WakePeriods
open LeanLibrary.FourRayReturn LeanLibrary.MovingReturnBoundary LeanLibrary.ReturnMembership
open LeanLibrary.SatelliteWakeMark LeanLibrary.LocalWake LeanLibrary.CriticalVisits
open LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays LeanLibrary.FiniteFrontierTests
open LeanLibrary.CriticalReturnTests
open LeanLibrary.CompactSides LeanLibrary.FiniteSeparation LeanLibrary.FiniteCutCore
open LeanLibrary.ParameterRays LeanLibrary.ClosedParameters LeanLibrary.DynamicalRays
open LeanLibrary.FiniteReturnFrontier
open LeanLibrary.ClosedReturnMap LeanLibrary.TrappedReturn LeanLibrary.ReturnConnectivity LeanLibrary.ReturnMembership
open LeanLibrary.MandelbrotConnected
open LeanLibrary.ReturnLocus
open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.ClosedComponents
open LeanLibrary.RationalLanding LeanLibrary.FourRayReturn LeanLibrary.ReturnMembership
open LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteSector

theorem component_self {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
    {c : ℂ} (S : ∀ i, LevelSector p H θ r i) (ht : ∀ i, c ∈ levelLocus S i) (i : ℕ) :
    c ∈ levelComponent S c i := by
  -- BEGIN PROOF
  exact mem_connectedComponentIn (ht i)
  -- END PROOF

end LeanLibrary.LocalSatelliteCriterion
