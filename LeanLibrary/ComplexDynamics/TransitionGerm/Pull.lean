module

public import LeanLibrary.ComplexDynamics.TransitionGerm.Defs

public section

namespace LeanLibrary.TransitionGerm

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep

theorem pull_germ {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {m k : ℕ} {a y : ℂ}
    (hy : CommutesAt P R k y) (ht : Tendsto (f^[m]) (𝓝 a) (𝓝 y))
    (he : ∀ᶠ z in 𝓝 a, project P (f^[m] z) = project P z) :
    CommutesAt P R (m+k) a := by
  -- BEGIN PROOF
  have hy' : ∀ᶠ z in 𝓝 y, R (project P z) = project P (f^[k] z) := hy
  have hcomp := ht.eventually hy'
  change ∀ᶠ z in 𝓝 a, R (project P z) = project P (f^[m+k] z)
  filter_upwards [hcomp, he] with z hz hp
  rw [Nat.add_comm m k, Function.iterate_add_apply, ← hp]
  exact hz
  -- END PROOF

end LeanLibrary.TransitionGerm
