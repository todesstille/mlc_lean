module

public import LeanLibrary.ComplexDynamics.OuterBands.Defs

public section

namespace LeanLibrary.OuterBands

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap
open LeanLibrary.OuterCoordinates

theorem inv_domain_anti {K U : Set ℂ} (hi : K ⊆ U) : invDomain U ⊆ invDomain K := by
  -- BEGIN PROOF
  rintro z (hzero | hout)
  · exact Or.inl hzero
  · exact Or.inr fun hz => hout (hi hz)
  -- END PROOF

end LeanLibrary.OuterBands
