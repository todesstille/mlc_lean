module

public import LeanLibrary.ComplexDynamics.NestedPlaneHulls.Compact
public import LeanLibrary.ComplexDynamics.NestedPlaneHulls.Far
public import LeanLibrary.ComplexDynamics.NestedPlaneHulls.Path
public import LeanLibrary.ComplexDynamics.NestedPlaneHulls.Avoid
public import LeanLibrary.ComplexDynamics.NestedPlaneHulls.Exit
public import LeanLibrary.ComplexDynamics.NestedPlaneHulls.Monotone

public section
noncomputable section

namespace LeanLibrary.NestedPlaneHulls

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.ExteriorWitness LeanLibrary.DecreasingContinua

variable {K : ℕ → Set ℂ}

theorem hull_intersection (ha : Antitone K) (hk : ∀ i, IsCompact (K i))
    (hf : IsConnected (⋂ i, K i)ᶜ) :
    (⋂ i, filledHull (K i)) = ⋂ i, K i := by
  refine Subset.antisymm ?_ (iInter_mono fun _ => subset_filledHull)
  intro z hz
  by_contra hn
  obtain ⟨w,hw⟩ := outside_hull (hk 0)
  obtain ⟨L,hl,hc,hi,hz',hw'⟩ := hull_path hk hf hn hw
  obtain ⟨i,he⟩ := eventual_path ha hk hl hi
  have hw'' : w ∉ filledHull (K i) := fun h => hw (nested_hulls ha (Nat.zero_le i) h)
  exact exit_by_path hc he hz' hw' hw'' (mem_iInter.mp hz i)

theorem hull_in_neighborhood (ha : Antitone K) (hk : ∀ i, IsCompact (K i))
    (hf : IsConnected (⋂ i, K i)ᶜ) {V : Set ℂ} (ho : IsOpen V) (hi : (⋂ i, K i) ⊆ V) :
    ∃ i, filledHull (K i) ⊆ V :=
  nested_neighborhood (nested_hulls ha) (fun i => compact_hull (hk i)) ho
    (by rw [hull_intersection ha hk hf]; exact hi)

end LeanLibrary.NestedPlaneHulls
