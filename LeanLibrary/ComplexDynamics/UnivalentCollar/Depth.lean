module

public import LeanLibrary.ComplexDynamics.UnivalentCollar.Defs

public section

namespace LeanLibrary.UnivalentCollar

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.ExteriorWitness LeanLibrary.DecreasingContinua
open LeanLibrary.NestedPlaneHulls
open LeanLibrary.CharacteristicGap LeanLibrary.ClosedRay LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.SectorCoordinates LeanLibrary.SectorFrontier LeanLibrary.SectorCuts
open LeanLibrary.ExteriorSector LeanLibrary.SectorExterior LeanLibrary.FiniteBoundary LeanLibrary.DynamicalRays
open LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm LeanLibrary.ClosedReturnMap LeanLibrary.FourRayReturn
open LeanLibrary.FilledSector
open LeanLibrary.MandelbrotConnected LeanLibrary.ExternalPotential LeanLibrary.ConnectedSublevel
open LeanLibrary.ReturnHeights LeanLibrary.ExternalUniformization
open LeanLibrary.SectorCollars
open LeanLibrary.CompactUnivalence LeanLibrary.ConformalPullback LeanLibrary.ClosedBranch
open LeanLibrary.TrappedReturn LeanLibrary.QuadraticDegree LeanLibrary.QuadraticPreimage

theorem equal_iterate_height {c v z : ℂ} {m : ℕ}
    (he : (quadraticMap c)^[m] v = (quadraticMap c)^[m] z) : potential c v = potential c z := by
  -- BEGIN PROOF
  have hp := congrArg (potential c) he
  rw [quadratic_height, quadratic_height] at hp
  have hn : (0 : ℝ) < 2 ^ m := pow_pos (by norm_num) _
  exact (mul_left_cancel₀ hn.ne' hp)
  -- END PROOF

end LeanLibrary.UnivalentCollar
