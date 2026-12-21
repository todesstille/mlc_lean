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

theorem eventual_speed_limit {u : ℕ → ℂ} (he : ∀ R : ℝ, 13 ≤ R → ∀ᶠ n in atTop, ‖u n - 1‖ ≤ 4/R) :
    Tendsto u atTop (𝓝 1) := by
  -- BEGIN PROOF
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let R := max 13 (8/ε)
  have hr : (13 : ℝ) ≤ R := le_max_left _ _
  have hb : (8 : ℝ) / ε ≤ R := le_max_right _ _
  have hp : 0 < R := by linarith
  have hlt : 4/R < ε := by
    apply (div_lt_iff₀ hp).mpr
    have hh := (div_le_iff₀ hε).mp hb
    nlinarith
  filter_upwards [he R hr] with n hn
  rw [dist_eq_norm]
  exact hn.trans_lt hlt
  -- END PROOF

end LeanLibrary.FatouRange
