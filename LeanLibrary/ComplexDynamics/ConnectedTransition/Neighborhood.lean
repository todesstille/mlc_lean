module

public import LeanLibrary.ComplexDynamics.ConnectedTransition.Defs

public section

namespace LeanLibrary.ConnectedTransition

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift

theorem stays_projected {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {U : Set ℂ} (ho : IsOpen U) {y : ℂ}
    (hy : y ∈ P.region) (hu : project P y ∈ U) :
    ∀ᶠ z in 𝓝[≠] y, project P z ∈ U := by
  -- BEGIN PROOF
  have hc := (project_regular P hy).1.continuousAt
  have he : ∀ᶠ z in 𝓝 y, project P z ∈ U := hc (ho.mem_nhds hu)
  exact he.filter_mono nhdsWithin_le_nhds
  -- END PROOF

end LeanLibrary.ConnectedTransition
