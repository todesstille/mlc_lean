module

public import LeanLibrary.ComplexDynamics.CriticalOrbit.Defs

public section

namespace LeanLibrary.CriticalOrbit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.CriticalPetal

theorem post_injective {h : ℂ → ℂ} (hs : ∀ n, post h n ∈ petal)
    (ha : ∀ w ∈ petal, height w + 1 ≤ height (h w)) : Injective (post h) := by
  -- BEGIN PROOF
  have hmono : StrictMono (height ∘ post h) := by
    apply strictMono_nat_of_lt_succ
    intro n
    change height (post h n) < height (post h (n+1))
    have he : post h (n+1) = h (post h n) := Function.iterate_succ_apply' h n _
    rw [he]
    linarith [ha _ (hs n)]
  intro m n he
  exact hmono.injective (congrArg height he)
  -- END PROOF

end LeanLibrary.CriticalOrbit
