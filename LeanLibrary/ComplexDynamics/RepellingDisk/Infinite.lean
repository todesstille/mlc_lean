module

public import LeanLibrary.ComplexDynamics.RepellingDisk.Defs

public section

namespace LeanLibrary.RepellingDisk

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
open LeanLibrary.UnivalentCollar
open LeanLibrary.OrbitCut

theorem bounded_expansion {R L d : ℝ} (hl : 1 < L) (hd : 0 ≤ d)
    (hb : ∀ i : ℕ, L^i * d ≤ R) : d = 0 := by
  -- BEGIN PROOF
  by_contra hn
  have hp : 0 < d := lt_of_le_of_ne hd (Ne.symm hn)
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (R / d) hl
  exact (not_lt_of_ge (hb i)) ((div_lt_iff₀ hp).mp hi)
  -- END PROOF

end LeanLibrary.RepellingDisk
