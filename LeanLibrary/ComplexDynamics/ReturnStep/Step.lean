module

public import LeanLibrary.ComplexDynamics.ReturnStep.Defs

public section

namespace LeanLibrary.ReturnStep

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection

theorem make_step {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {a y : ℂ} {m k : ℕ}
    (hk : 0 < k) (hc : Crossing P k y)
    (ht : P.width - 3/2 ≤ ((m+k : ℕ) : ℝ)) (hs : Segment f (V \ {0}) a (m+k))
    (he : f^[m+k] a = f^[k] y) (hp : project P (f^[k] y) = R (project P a)) :
    ValidStep P R a (m+k) := by
  -- BEGIN PROOF
  exact ⟨by omega, ht, hs, he.symm ▸ hc.finish, he.symm ▸ hp⟩
  -- END PROOF

end LeanLibrary.ReturnStep
