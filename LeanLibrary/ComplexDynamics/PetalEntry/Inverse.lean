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

theorem large_abscissa_small {h : ℂ → ℂ} (hh : h ∈ baseClass) {z : ℂ} (hp : 0 < (transit h z).re) :
    ‖z‖ ≤ (transit h z).re⁻¹ := by
  -- BEGIN PROOF
  have hb := transit_bound hh (transit h z)
  rw [transit_involution hh] at hb
  exact hb.trans (inv_anti₀ hp (Complex.re_le_norm _))
  -- END PROOF

end LeanLibrary.PetalEntry
