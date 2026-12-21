module

public import LeanLibrary.ComplexDynamics.ExteriorRiemannMap.Defs

public section

namespace LeanLibrary.ExteriorRiemannMap

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback

theorem inv_symmetric {K : Set ℂ} (h : SymmetricSet K) : SymmetricSet (invDomain K) := by
  -- BEGIN PROOF
  intro w
  change (-w = 0 ∨ (-w)⁻¹ ∉ K) ↔ (w = 0 ∨ w⁻¹ ∉ K)
  rw [neg_eq_zero, inv_neg, h]
  -- END PROOF

end LeanLibrary.ExteriorRiemannMap
