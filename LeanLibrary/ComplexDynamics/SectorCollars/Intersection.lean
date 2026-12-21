module

public import LeanLibrary.ComplexDynamics.SectorCollars.Defs

public section

namespace LeanLibrary.SectorCollars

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

theorem thin_limit {g : ℂ → ℂ} {c x : ℂ} {S : Set ℂ}
    (h : ExteriorChart c g) (hx : x ∈ closure S) (ht : Tendsto thinLevel atTop (𝓝 0)) :
    (⋂ i, shrinkingCollar c x S i) ⊆ closure S ∩ filled c := by
  -- BEGIN PROOF
  intro z hz
  have hm (i : ℕ) : (z ∈ closure S ∪ closedBall x (thinLevel i)) ∧
      potential c z ≤ thinLevel i := mem_iInter.mp hz i
  constructor
  · by_contra hn
    have hdist (i : ℕ) : dist z x ≤ thinLevel i :=
      Metric.mem_closedBall.mp ((hm i).1.resolve_left hn)
    have he : z = x := dist_eq_zero.mp (le_antisymm (ge_of_tendsto' ht hdist) dist_nonneg)
    exact hn (he.symm ▸ hx)
  · by_contra hn
    exact (outside_positive h (outside_iff.mpr hn)).not_ge
      (ge_of_tendsto' ht (fun i => (hm i).2))
  -- END PROOF

end LeanLibrary.SectorCollars
