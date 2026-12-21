module

public import LeanLibrary.ComplexDynamics.StrictCollar.Defs

public section

namespace LeanLibrary.StrictCollar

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

theorem low_sector_edge {g : ℂ → ℂ} {c x : ℂ} {a b : ℝ} {m : ℕ} (h : CharacteristicGap c g x a b m)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧
      ∀ z ∈ closure (characteristicSector g x a b), potential c z ≤ η →
        z ∈ characteristicSector g x a b ∪ ball x δ := by
  -- BEGIN PROOF
  let S := characteristicSector g x a b
  obtain ⟨hp, ha, ht⟩ := thin_data
  have hx : x ∈ closure S :=
    boundary_tip_close h.landing.left
      (fun r hr => boundary_rays_close h.landing h.lower h.upper (Or.inl rfl) hr)
  have hc := h.landing.left.chart
  have hm : Antitone (shrinkingCollar c x S) :=
    fun _ _ hij => collar_mono (ha hij) (ha hij) c x S
  have hk (i : ℕ) : IsCompact (shrinkingCollar c x S i) :=
    collar_compact hc x S (thinLevel i) (thin_le_one ha i)
  have hl : (⋂ i, shrinkingCollar c x S i) ⊆ S ∪ ball x δ := by
    intro z hz
    obtain ⟨hS, hf⟩ := thin_limit hc hx ht hz
    rcases filled_sector_closure h.landing hf hS with rfl | hs
    · exact Or.inr (mem_ball_self hd)
    · exact Or.inl hs
  obtain ⟨i, hi⟩ := nested_neighborhood hm hk ((sector_is_open h.landing).union isOpen_ball) hl
  refine ⟨min δ (thinLevel i), lt_min hd (hp i), min_le_left _ _, ?_⟩
  intro z hz he
  exact hi ⟨Or.inl hz, show potential c z ≤ thinLevel i from he.trans (min_le_right _ _)⟩
  -- END PROOF

end LeanLibrary.StrictCollar
