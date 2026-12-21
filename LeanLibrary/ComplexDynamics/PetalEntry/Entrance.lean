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

theorem entry_tail {h : ℂ → ℂ} {z : ℂ} (ht : Tendsto (abscissa h z) atTop atTop) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, h^[n] z ∈ attracting h R := by
  -- BEGIN PROOF
  exact ht.eventually (eventually_gt_atTop R)
  -- END PROOF

end LeanLibrary.PetalEntry
