module

public import LeanLibrary.ComplexDynamics.PetalEntry.Defs

public section

namespace LeanLibrary.PetalEntry

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics
open LeanLibrary.ParabolicCoordinate

theorem abscissa_step {h : ℂ → ℂ} {z : ℂ} {i : ℕ}
    (ht : (transit h (h^[i] z)).re + 1/2 ≤ (transit h (h (h^[i] z))).re) :
    abscissa h z i + 1/2 ≤ abscissa h z (i+1) := by
  -- BEGIN PROOF
  simpa only [abscissa, iterate_succ_apply'] using ht
  -- END PROOF

end LeanLibrary.PetalEntry
