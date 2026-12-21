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

theorem abscissa_limit {h : ℂ → ℂ} {z : ℂ} (ht : Tendsto (abscissa h z) atTop atTop)
    (hb : ∀ᶠ n in atTop, ‖h^[n] z‖ ≤ (abscissa h z n)⁻¹) :
    Tendsto (fun n : ℕ => h^[n] z) atTop (𝓝 0) := by
  -- BEGIN PROOF
  exact squeeze_zero_norm' hb (tendsto_inv_atTop_zero.comp ht)
  -- END PROOF

end LeanLibrary.PetalEntry
