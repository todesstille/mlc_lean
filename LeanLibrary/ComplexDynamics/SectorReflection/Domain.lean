module

public import LeanLibrary.ComplexDynamics.SectorReflection.Defs

public section

namespace LeanLibrary.SectorReflection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation
open scoped ComplexConjugate

theorem domain_conj (he : ∀ z : ℂ, conj z ∈ ellipse ↔ z ∈ ellipse)
    (hl : ∀ z : ℂ, conj (L z) = L (conj z)) :
    MapsTo (fun z : ℂ => conj z) domainV domainV := by
  -- BEGIN PROOF
  intro z hz
  change z ∈ insert (0 : ℂ) (L '' ellipseᶜ) at hz
  change conj z ∈ insert (0 : ℂ) (L '' ellipseᶜ)
  rcases mem_insert_iff.mp hz with rfl | ⟨w, hw, rfl⟩
  · exact mem_insert_iff.mpr (Or.inl (map_zero _))
  · refine mem_insert_iff.mpr (Or.inr ⟨conj w, ?_, (hl w).symm⟩)
    exact fun hc ↦ hw ((he w).mp hc)
  -- END PROOF

end LeanLibrary.SectorReflection
