module

public import LeanLibrary.ComplexDynamics.FilledSector.Defs

public section

namespace LeanLibrary.FilledSector

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.ExteriorWitness LeanLibrary.DecreasingContinua
open LeanLibrary.NestedPlaneHulls
open LeanLibrary.CharacteristicGap LeanLibrary.ClosedRay LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.SectorCoordinates LeanLibrary.SectorFrontier LeanLibrary.SectorCuts
open LeanLibrary.ExteriorSector LeanLibrary.SectorExterior LeanLibrary.FiniteBoundary LeanLibrary.DynamicalRays
open LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm LeanLibrary.ClosedReturnMap LeanLibrary.FourRayReturn

theorem opposite_overlap {g : ℂ → ℂ} {c x : ℂ} {a b : ℝ} {m : ℕ}
    (h : CharacteristicGap c g x a b m) : (outside c ∩ oppositeSide g x a b).Nonempty := by
  -- BEGIN PROOF
  obtain ⟨t, hbt, ht⟩ := exists_between h.upper
  exact ⟨dynRay g (direction t) 1,
    h.landing.left.chart.bijective.mapsTo (ray_arg (direction_norm t) zero_lt_one).1,
    beyond_rays h.landing h.lower hbt ht zero_lt_one⟩
  -- END PROOF

end LeanLibrary.FilledSector
