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

theorem step_bound {h : ℂ → ℂ} (hh : h ∈ baseClass) {z : ℂ} (hz : ‖z‖ ≤ radius) :
    ‖stepVec h z‖ ≤ 4 * ‖z‖ ^ 2 := by
  -- BEGIN PROOF
  have he : stepVec h z = z * (slopeMap h z - 1) := by
    rw [stepVec, ← slope_product (base_data hh) z, mul_sub, mul_one]
  rw [he, norm_mul]
  calc
    ‖z‖ * ‖slopeMap h z - 1‖ ≤ ‖z‖ * (4 * ‖z‖) :=
      mul_le_mul_of_nonneg_left (slope_close hh hz).1 (norm_nonneg _)
    _ = 4 * ‖z‖ ^ 2 := by ring
  -- END PROOF

end LeanLibrary.PetalDisks
