module

public import LeanLibrary.ComplexDynamics.CriticalNeighborhood.Defs

public section

namespace LeanLibrary.CriticalNeighborhood

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics
open LeanLibrary.ParabolicCoordinate
open LeanLibrary.PetalEntry LeanLibrary.CriticalPetal LeanLibrary.CriticalOrbit LeanLibrary.TwistedDomains

theorem larger_preimage {g : ℂ → ℂ} (hg : IsSchlicht g) {v : ℂ} (hv : ‖v‖ ≤ 3/40) :
    ∃ z, ‖z‖ ≤ 1/10 ∧ g z = v := by
  -- BEGIN PROOF
  have hb : v ∈ ball (0 : ℂ) (1/4) := mem_ball_zero_iff.mpr (by linarith)
  obtain ⟨z, hz, he⟩ := Complex.ball_one_fourth_subset_image_of_isSchlicht hg hb
  have hlo := (Complex.norm_bounds_of_isSchlicht hg hz).1
  rw [he] at hlo
  have hp := (div_le_iff₀ (by positivity : 0 < (1 + ‖z‖)^2)).mp (hlo.trans hv)
  have hs : ‖z‖^2 ≤ ‖z‖ := by
    simpa only [pow_two, one_mul] using
      mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le (norm_nonneg z)
  exact ⟨z, by nlinarith only [hp, hs], he⟩
  -- END PROOF

end LeanLibrary.CriticalNeighborhood
