module

public import LeanLibrary.ComplexDynamics.OuterBands.Compact
public import LeanLibrary.ComplexDynamics.OuterBands.Subset
public import LeanLibrary.ComplexDynamics.OuterBands.Maximum
public import LeanLibrary.ComplexDynamics.OuterBands.Band
public import LeanLibrary.ComplexDynamics.OuterBands.Transfer
public import LeanLibrary.ComplexDynamics.OuterBands.Hole

public section
noncomputable section

namespace LeanLibrary.OuterBands

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap
open LeanLibrary.OuterCoordinates

theorem outer_band_exists {K U : Set ℂ} {f : ℂ → ℂ} (h : OuterMap K f)
    (ho : IsOpen U) (hi : K ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ MapsTo (outerPoint K f) (outerBand r) U := by
  obtain ⟨r,hr,ht,he⟩ := compact_coordinate_gap h
    (compact_inverse_far ho (hi h.continuum.zero)) (inv_domain_anti hi)
    ⟨0,Or.inl rfl⟩
  exact ⟨r,hr,ht,band_within h (band_punctured hr) he⟩

theorem outer_band_small {K : Set ℂ} {f : ℂ → ℂ} (h : OuterMap K f) :
    ∃ r R : ℝ, 0 < r ∧ r < 1 ∧ 0 < R ∧
      MapsTo (outerPoint K f) (outerBand r) (ball (0 : ℂ) R) := by
  obtain ⟨R,hr,hi⟩ := h.continuum.compact.isBounded.subset_ball_lt 0 0
  obtain ⟨r,hp,ht,hm⟩ := outer_band_exists h isOpen_ball hi
  exact ⟨r,R,hp,ht,hr,hm⟩

end LeanLibrary.OuterBands
