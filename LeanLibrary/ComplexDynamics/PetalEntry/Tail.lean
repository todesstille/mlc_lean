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

theorem small_tail {h : ℂ → ℂ} {z : ℂ} (ht : Escapes h z) :
    ∀ᶠ n in atTop, ‖h^[n] z‖ ≤ radius := by
  -- BEGIN PROOF
  have hn : ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ ball (0 : ℂ) radius :=
    ball_mem_nhds _ (by norm_num [radius])
  exact (ht.2.eventually hn).mono (fun _ hz => (mem_ball_zero_iff.mp hz).le)
  -- END PROOF

end LeanLibrary.PetalEntry
