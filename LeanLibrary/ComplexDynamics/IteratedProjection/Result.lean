module

public import LeanLibrary.ComplexDynamics.IteratedProjection.Start
public import LeanLibrary.ComplexDynamics.IteratedProjection.Continuous
public import LeanLibrary.ComplexDynamics.IteratedProjection.Germ
public import LeanLibrary.ComplexDynamics.IteratedProjection.Clock
public import LeanLibrary.ComplexDynamics.IteratedProjection.Append
public import LeanLibrary.ComplexDynamics.IteratedProjection.Representative
public import LeanLibrary.ComplexDynamics.IteratedProjection.Prescribe
public import LeanLibrary.ComplexDynamics.IteratedProjection.Projection
public import LeanLibrary.ComplexDynamics.IteratedProjection.Induction

public section
noncomputable section

namespace LeanLibrary.IteratedProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm

variable {f R : ℂ → ℂ} {U V : Set ℂ} {P : PetalData f V} {a x y : ℂ} {k n t : ℕ}

theorem extend_to (hk : 0 < k) (h : Passage P R a n t) (hx : project P a = x)
    (hc : Crossing P k y) (hp : project P y = R^[n] x) (hg : CommutesAt P R k y) :
    ∃ s, Passage P R a (n+1) s ∧ f^[s] a = f^[k] y := by
  obtain ⟨d,hd,he,hf⟩ := prescribed_step hk h.finish hc
    (hp.trans (passage_projects h hx).symm) hg
  have hcomp := compose_germs h.germ (passage_continuous h) he
  have ht := compose_times h.count h.time hd.positive hd.time
  refine ⟨t+d,append_passage h hd hcomp ht,?_⟩
  rw [add_comm t d,Function.iterate_add_apply]
  exact hf

theorem iterate_projection (hr : AnalyticRestriction P k R U) (ha : LeftPoint P a)
    (hx : project P a = x) (hu : ∀ i < n, R^[i] x ∈ U \ {0}) :
    ∃ t, Passage P R a n t := by
  refine finite_passage (empty_passage R ha) ?_ hu
  intro i t h hi
  obtain ⟨z,hc,hp,hg⟩ := edge_from_restriction hr hi
  obtain ⟨s,hs,_⟩ := extend_to hr.positive h hx hc hp hg
  exact ⟨s,hs⟩

end LeanLibrary.IteratedProjection
