module

public import LeanLibrary.ComplexDynamics.SectorCollars.Monotone
public import LeanLibrary.ComplexDynamics.SectorCollars.Compact
public import LeanLibrary.ComplexDynamics.SectorCollars.AtZero
public import LeanLibrary.ComplexDynamics.SectorCollars.Intersection
public import LeanLibrary.ComplexDynamics.SectorCollars.Initial
public import LeanLibrary.ComplexDynamics.SectorCollars.Open

public section
noncomputable section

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

theorem small_collars {g : ℂ → ℂ} {c x : ℂ} {a b : ℝ} {m : ℕ} {T : Set ℂ}
    (h : CharacteristicGap c g x a b m) (ho : IsOpen T) (hi : sectorBase c x g a b ⊆ T) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ η : ℝ, η ≤ δ →
      filledHull (collar c x (characteristicSector g x a b) δ η) ⊆ T := by
  let S := characteristicSector g x a b
  have hc := h.landing.left.chart
  have hx : x ∈ closure S := (base_point h).1
  obtain ⟨hp,ha,ht⟩ := thin_data
  have hm : Antitone (shrinkingCollar c x S) :=
    fun _ _ he => collar_mono (ha he) (ha he) _ _ _
  have hk : ∀ i, IsCompact (shrinkingCollar c x S i) :=
    fun i => collar_compact hc x S (thinLevel i) (thin_le_one ha i)
  have he : (⋂ i, shrinkingCollar c x S i) = sectorBase c x g a b :=
    Subset.antisymm (thin_limit hc hx ht) (subset_iInter fun i => thin_base hx i (hp i))
  have hf : IsConnected (⋂ i, shrinkingCollar c x S i)ᶜ := by
    rw [he]
    exact base_full h
  obtain ⟨i,hi'⟩ := hull_in_neighborhood hm hk hf ho (by rw [he]; exact hi)
  exact ⟨thinLevel i,hp i,thin_le_one ha i,
    fun _ hη => (filledHull_mono (collar_mono (le_refl (thinLevel i)) hη c x S)).trans hi'⟩

end LeanLibrary.SectorCollars
