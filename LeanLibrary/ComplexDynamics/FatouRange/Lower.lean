module

public import LeanLibrary.ComplexDynamics.FatouRange.Defs

public section

namespace LeanLibrary.FatouRange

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
open LeanLibrary.PetalDisks LeanLibrary.AbelDistortion

theorem derivative_half {ψ : ℂ → ℂ} {R : ℝ} (hr : 13 ≤ R) (he : ‖deriv ψ 0 - 1‖ ≤ 4/R) :
    1/2 ≤ ‖deriv ψ 0‖ := by
  -- BEGIN PROOF
  have hp : 0 < R := by linarith
  have hb : (4 : ℝ) / R ≤ 1 / 2 := (div_le_iff₀ hp).mpr (by linarith)
  have ht := norm_sub_norm_le (1 : ℂ) (deriv ψ 0)
  rw [norm_one, norm_sub_rev] at ht
  linarith [he.trans hb]
  -- END PROOF

end LeanLibrary.FatouRange
