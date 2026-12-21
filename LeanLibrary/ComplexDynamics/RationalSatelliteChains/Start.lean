module

public import LeanLibrary.ComplexDynamics.RationalSatelliteChains.Defs

public section

namespace LeanLibrary.RationalSatelliteChains

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParabolicRoots LeanLibrary.ClosedComponents LeanLibrary.RationalAttachments
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.MultiplierRegularity
open LeanLibrary.SatelliteAttachment LeanLibrary.MilnorUniformization LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteRootData
open LeanLibrary.CharacteristicPair LeanLibrary.NeutralChords LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays
open LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods LeanLibrary.ChildInWake
open LeanLibrary.PeriodicParameterPair LeanLibrary.SatelliteWakeMark LeanLibrary.DynamicalRays
open LeanLibrary.SatelliteSector
open LeanLibrary.NestedWakes
open LeanLibrary.SatelliteTower
open LeanLibrary.DecreasingContinua
open LeanLibrary.InfiniteSatelliteMarks
open LeanLibrary.CardioidPortrait

theorem cardioid_component (h : hyperbolicOfPeriod 1 = mainCardioid) : IsHypComponent 1 mainCardioid := by
  -- BEGIN PROOF
  unfold IsHypComponent
  rw [h]
  refine ⟨0, zero_mem_mainCardioid, Subset.antisymm ?_ (connectedComponentIn_subset _ _)⟩
  exact (cardioid_connected cardioid_image).subset_connectedComponentIn zero_mem_mainCardioid Subset.rfl
  -- END PROOF

end LeanLibrary.RationalSatelliteChains
