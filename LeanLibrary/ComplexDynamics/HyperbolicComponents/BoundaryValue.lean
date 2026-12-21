module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem boundary_value {p : ℕ} {b c : ℂ}
    (hk : IsCompact (closure (region p b)))
    (hm : MapsTo (mu p) (region p b) disk)
    (hc : c ∈ closure (region p b)) :
    ∃ l, (c,l) ∈ closure ((fun x => (x,mu p x)) '' region p b) := by
  -- BEGIN PROOF
  let G := (fun x => (x, mu p x)) '' region p b
  have hsub : closure G ⊆ closure (region p b) ×ˢ closedBall (0 : ℂ) 1 := by
    apply closure_minimal _ (isClosed_closure.prod isClosed_closedBall)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨subset_closure hx, ball_subset_closedBall (hm hx)⟩
  have hG : IsCompact (closure G) :=
    (hk.prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset isClosed_closure hsub
  have hproj : region p b ⊆ Prod.fst '' closure G := by
    intro x hx
    exact ⟨(x, mu p x), subset_closure (mem_image_of_mem _ hx), rfl⟩
  have hc' := closure_minimal hproj (hG.image continuous_fst).isClosed hc
  obtain ⟨⟨a, l⟩, hal, rfl⟩ := hc'
  exact ⟨l, hal⟩
  -- END PROOF

end LeanLibrary.HyperbolicComponents
