module

public import LeanLibrary.ComplexDynamics.GermTransfer.Defs

public section

namespace LeanLibrary.GermTransfer

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm

theorem germ_of_motion {c : ℂ} {U : Set ℂ} {H : ℂ → ℂ} {F : unitInterval × ℂ → ℂ}
    (h : Motion H F) (ho : IsOpen U) (hu : filled c ⊆ U) (hi : H 0 ∈ filled c)
    (hp : MapsTo H (U ∩ outside c) (outside c))
    (he : ∀ w ∈ U, H (quadraticMap c w) = quadraticMap c (H w)) :
    GermData c U H := by
  -- BEGIN PROOF
  obtain ⟨A, ha, hA⟩ := direct_of_motion h
  exact ⟨ho, hu, (motion_end h).1.continuousOn, hi, hp, he,
    ⟨A, ha.mono inter_subset_right, fun w hw => hA w hw.2⟩⟩
  -- END PROOF

end LeanLibrary.GermTransfer
