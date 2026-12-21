module

public import LeanLibrary.ComplexDynamics.ReturnFilledSet.Defs

public section

namespace LeanLibrary.ReturnFilledSet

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
open LeanLibrary.RepellingDisk
open LeanLibrary.SheetNeighborhood
open LeanLibrary.SheetTarget
open LeanLibrary.StrictCollar
open LeanLibrary.FilledCollar
open LeanLibrary.ParameterRayCuts
open LeanLibrary.FullPlaneDomains
open LeanLibrary.FullTrappedSet LeanLibrary.ProperComponent
open LeanLibrary.FullPreimages
open LeanLibrary.ReturnIntersection LeanLibrary.ReturnConnectivity LeanLibrary.FullPlaneDomains
open LeanLibrary.BufferedReturn

theorem stays_filled {g : ℂ → ℂ} {c z : ℂ} {p : ℕ} {D : Set ℂ}
    (h : ExteriorChart c g) (hp : 0 < p) (hb : Bornology.IsBounded D)
    (hz : z ∈ staysIn ((quadraticMap c)^[p]) D) : z ∈ filled c := by
  -- BEGIN PROOF
  by_contra hn
  have hpos : 0 < potential c z := outside_positive h (outside_iff.mpr hn)
  have hc := hb.isCompact_closure.bddAbove_image (continuous_potential c).continuousOn
  obtain ⟨B, hB⟩ := bddAbove_def.mp hc
  have htwo : 1 < (2 : ℝ)^p := one_lt_pow₀ (by norm_num) hp.ne'
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (B / potential c z) htwo
  have hu := hB _ (mem_image_of_mem (potential c) (subset_closure (hz i)))
  rw [heights_return (fun w => quadratic_height c w p) z i] at hu
  exact ((div_lt_iff₀ hpos).mp hi).not_ge hu
  -- END PROOF

end LeanLibrary.ReturnFilledSet
