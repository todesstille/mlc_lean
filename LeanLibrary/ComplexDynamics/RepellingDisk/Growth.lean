module

public import LeanLibrary.ComplexDynamics.RepellingDisk.Defs

public section

namespace LeanLibrary.RepellingDisk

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

theorem slope_growth {f : ℂ → ℂ} {x : ℂ} {L : ℝ} (hf : f x = x)
    (hs : ∀ᶠ z in 𝓝[≠] x, L < ‖slope f x z‖) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ ball x r, L * dist z x ≤ dist (f z) x := by
  -- BEGIN PROOF
  have hn : {z : ℂ | z ≠ x → L < ‖slope f x z‖} ∈ 𝓝 x := by
    change ∀ᶠ z in 𝓝 x, z ≠ x → L < ‖slope f x z‖
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
      (eventually_nhdsWithin_iff.mp hs)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨r, hr, ?_⟩
  intro z hz
  by_cases hzx : z = x
  · subst z
    simp [hf]
  · have hlt : L < ‖slope f x z‖ := hball hz hzx
    rw [slope_def_field, hf, norm_div] at hlt
    rw [dist_eq_norm, dist_eq_norm]
    exact ((lt_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hzx))).mp hlt).le
  -- END PROOF

end LeanLibrary.RepellingDisk
