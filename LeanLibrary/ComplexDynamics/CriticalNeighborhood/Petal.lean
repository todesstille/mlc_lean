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

theorem petal_bound {z : ℂ} (hz : z ∈ petal) : z ≠ 0 ∧ ‖z‖ ≤ 4/27 := by
  -- BEGIN PROOF
  have hy : (27 : ℝ) / 2 ≤ ((-z / 2)⁻¹).re := hz
  obtain ⟨hn, hb⟩ := height_radius (by norm_num : (0 : ℝ) < 27 / 2) hy
  refine ⟨fun he ↦ hn (by simp [he]), ?_⟩
  rw [norm_div, norm_neg, Complex.norm_two] at hb
  linarith
  -- END PROOF

end LeanLibrary.CriticalNeighborhood
