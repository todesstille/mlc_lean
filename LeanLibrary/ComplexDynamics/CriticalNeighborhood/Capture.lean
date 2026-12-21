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

theorem capture_petal {h : ℂ → ℂ} (hb : ∀ z ∈ petal, z ≠ 0 ∧ ‖z‖ ≤ 4/27)
    (hg : ∀ z ∈ petal, height z + 1 ≤ height (h z)) : petal ⊆ funnel h := by
  -- BEGIN PROOF
  intro z hz
  have hh : 27/2 ≤ height z := hz
  refine ⟨mem_ball_zero_iff.mpr ((hb z hz).2.trans_lt (by norm_num)), ?_⟩
  change 27/2 < height (h z)
  linarith [hg z hz]
  -- END PROOF

end LeanLibrary.CriticalNeighborhood
