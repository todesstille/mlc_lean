module

public import LeanLibrary.ComplexDynamics.PetalDisks.Defs

public section

namespace LeanLibrary.PetalDisks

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
open LeanLibrary.CriticalNeighborhood LeanLibrary.AbelContinuation
open LeanLibrary.CriticalFatou

theorem step_separation {z v : ℂ} {R : ℝ} (hn : z ≠ 0) (hs : 8 * R * ‖z‖ ≤ 1)
    (hd : ‖v-z‖ ≤ 4*R*‖z‖^2) : v ≠ 0 ∧ ‖z‖ ≤ 2*‖v‖ := by
  -- BEGIN PROOF
  have hm := mul_le_mul_of_nonneg_right hs (norm_nonneg z)
  have hc : ‖v - z‖ ≤ ‖z‖ / 2 := by nlinarith
  have ht := norm_sub_norm_le z v
  rw [norm_sub_rev z v] at ht
  have hn' := norm_pos_iff.mpr hn
  exact ⟨norm_pos_iff.mp (by linarith), by linarith⟩
  -- END PROOF

end LeanLibrary.PetalDisks
