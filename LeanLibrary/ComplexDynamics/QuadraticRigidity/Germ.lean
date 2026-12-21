module

public import LeanLibrary.ComplexDynamics.QuadraticRigidity.Defs

public section

namespace LeanLibrary.QuadraticRigidity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.ExternalLimits

theorem eventual_preservation {c x : ℂ} {g H : ℂ → ℂ} {a : ℕ → ℂ} {U : Set ℂ}
    (h : ExteriorChart c g) (p : GermData c U H) (hx : x ∈ filled c) (ha : Approach a)
    (hl : Tendsto (fun n => externalPoint g (a n)) atTop (𝓝 x)) :
    ContinuousAt H x ∧ ∀ᶠ n in atTop, H (externalPoint g (a n)) ∈ outside c := by
  -- BEGIN PROOF
  have hn : U ∈ 𝓝 x := p.openSet.mem_nhds (p.contains hx)
  refine ⟨p.continuous.continuousAt hn, ?_⟩
  have he : ∀ᶠ n in atTop, externalPoint g (a n) ∈ U := hl hn
  exact he.mono (fun n hw => p.preserves ⟨hw, h.bijective.mapsTo (ha.domain n)⟩)
  -- END PROOF

end LeanLibrary.QuadraticRigidity
