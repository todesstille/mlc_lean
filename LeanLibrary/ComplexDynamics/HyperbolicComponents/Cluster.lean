module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem lift_cluster {p : ℕ} {b c l : ℂ}
    (hb : ∀ w ∈ marked p disk, ‖w.1‖ ≤ 2 ∧ ‖w.2‖ ≤ 2)
    (hm : ∀ a z : ℂ, Attracts p a z → mu p a = value p (a,z))
    (hv : Continuous (value p))
    (hl : (c,l) ∈ closure ((fun x => (x,mu p x)) '' region p b)) :
    ∃ z, (c,z) ∈ closure (marked p disk) ∧ value p (c,z) = l := by
  -- BEGIN PROOF
  let B : Set ℂ := closedBall 0 2
  have hB : IsCompact B := isCompact_closedBall _ _
  have hbounded : marked p disk ⊆ B ×ˢ B := by
    intro w hw
    simpa only [B, mem_prod, mem_closedBall, dist_zero_right] using hb w hw
  have hcompact : IsCompact (closure (marked p disk)) :=
    (hB.prod hB).of_isClosed_subset isClosed_closure
      (closure_minimal hbounded (hB.isClosed.prod hB.isClosed))
  let F (w : ℂ × ℂ) := (w.1, value p w)
  have hF : Continuous F := continuous_fst.prodMk hv
  have hgraph : (fun x => (x, mu p x)) '' region p b ⊆ F '' closure (marked p disk) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz⟩ := connectedComponentIn_subset (locus p) b hx
    have hzDisk : value p (x, z) ∈ disk := by
      simpa only [disk, mem_ball, dist_zero_right] using hz.attracting
    refine ⟨(x, z), subset_closure ⟨hz.period, hzDisk⟩, ?_⟩
    simp only [F, ← hm x z hz]
  obtain ⟨⟨a, z⟩, hw, he⟩ := closure_minimal hgraph (hcompact.image hF).isClosed hl
  have hac : a = c := congrArg Prod.fst he
  subst a
  exact ⟨z, hw, congrArg Prod.snd he⟩
  -- END PROOF

end LeanLibrary.HyperbolicComponents
