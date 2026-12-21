module

public import LeanLibrary.ComplexDynamics.OuterCoordinates.Defs

public section

namespace LeanLibrary.OuterCoordinates

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap

theorem coordinate_analytic {K : Set ℂ} {f : ℂ → ℂ} (h : OuterMap K f) : AnalyticOnNhd ℂ (outerCoord f) Kᶜ := by
  -- BEGIN PROOF
  intro w hw
  have hn : w ≠ 0 := fun he => hw (he.symm ▸ h.continuum.zero)
  have hi : w⁻¹ ∈ invDomain K := Or.inr (by simpa only [inv_inv, Set.mem_compl_iff] using hw)
  exact ((riemann_conformal h).analytic _ hi).comp (analyticAt_inv hn)
  -- END PROOF

end LeanLibrary.OuterCoordinates
