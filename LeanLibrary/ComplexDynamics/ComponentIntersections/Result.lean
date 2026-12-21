module

public import LeanLibrary.ComplexDynamics.ComponentIntersections.Interior
public import LeanLibrary.ComplexDynamics.ComponentIntersections.Edges
public import LeanLibrary.ComplexDynamics.ComponentIntersections.Sheet
public import LeanLibrary.ComplexDynamics.ComponentIntersections.Transport
public import LeanLibrary.ComplexDynamics.ComponentIntersections.Germ
public import LeanLibrary.ComplexDynamics.ComponentIntersections.Mark
public import LeanLibrary.ComplexDynamics.ComponentIntersections.Landing
public import LeanLibrary.ComplexDynamics.ComponentIntersections.Shape
public import LeanLibrary.ComplexDynamics.ComponentIntersections.Common
public import LeanLibrary.ComplexDynamics.ComponentIntersections.Order
public import LeanLibrary.ComplexDynamics.ComponentIntersections.Bound
public import LeanLibrary.ComplexDynamics.ComponentIntersections.Singleton

public section
noncomputable section

namespace LeanLibrary.ComponentIntersections

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents

variable {p q r : ℕ} {a b c t z : ℂ} {F G : ℂ → ℂ}

theorem distinct_edges (h : Touch p q a b c)
    (hn : ¬ (p = q ∧ region p a = region q b)) :
    c ∈ frontier (region p a) ∧ c ∈ frontier (region q b) :=
  both_edges h hn (fun h k => interior_agreement h k)

theorem same_component (hp : 0 < p) (h : Extends p a F) (k : Extends p b G)
    (ht : Touch p p a b c) : region p a = region p b := by
  by_contra hn
  obtain ⟨ha,hb⟩ := distinct_edges ht (fun e => hn e.2)
  obtain ⟨l,z,hl,_,hx,_⟩ := edge_label h ha
  obtain ⟨u,w,hu,_,hy,_⟩ := edge_label k hb
  have he := transport_landing hp hl hu hx hy (shift_sheet hp b)
  exact hn (equal_components h k hl (equal_from_mark hp h k hl hx he))

/-- The neutral cycle can be marked at any point and at any neutral return. -/
theorem relative_label (hp : 0 < p) (h : Extends p a F)
    (hc : c ∈ frontier (region p a)) (hz : NeutralReturn r c z) :
    ∃ l, F l = c ∧ Label p (minimalPeriod (quadraticMap c) z) l
      (value (minimalPeriod (quadraticMap c) z) (c,z)) := by
  obtain ⟨l,w,hl,he,hw,hs⟩ := edge_label h hc
  have hk : NeutralReturn p c w := ⟨hp, hw.fixed, by rw [hw.mult, hl]⟩
  have hd := label_at_mark hs hw.mult
  rw [same_exact_multiplier hk hz, same_minimal hk hz] at hd
  exact ⟨l,he,hd⟩

/-- Distinct periods meeting in the closed plane force the smaller
period to be the exact one, and the larger component to meet at its root. -/
theorem ordered_contact (hp : 0 < p) (hlt : p < q) (h : Extends p a F)
    (k : Extends q b G) (ht : Touch p q a b c) :
    G 1 = c ∧ ∃ (l : ℂ) (s : ℕ), F l = c ∧ 1 < s ∧ q = p*s ∧
      IsPrimitiveRoot l s ∧ Realizes p c l := by
  obtain ⟨ha,hb⟩ := distinct_edges ht (fun e => hlt.ne e.1)
  obtain ⟨u,z,hu,hc,hz,hs⟩ := edge_label h ha
  have he : NeutralReturn p c z := ⟨hp,hz.fixed,by rw [hz.mult, hu]⟩
  obtain ⟨v,hv,hd⟩ := relative_label (hp.trans hlt) k hb he
  obtain ⟨hdp,hval,hv1,s,hs1,hq,hr⟩ := ordered_labels (neutral_minimal he).1 hlt
    (label_at_mark hs hz.mult) hd
  exact ⟨hv1 ▸ hv, u, s, hc, hs1, hq, hr, z, hdp.symm, hz.mult⟩

theorem intersection_singleton (hp : 0 < p) (hlt : p < q) (h : Extends p a F)
    (k : Extends q b G) (ht : Touch p q a b c) :
    closure (region p a) ∩ closure (region q b) = {G 1} :=
  only_root c ht (fun _ hx => (ordered_contact hp hlt h k hx).1)

theorem at_most_two_periods {U : ℂ → ℂ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : Extends p a F) (k : Extends q b G) (g : Extends r t U)
    (ha : c ∈ frontier (region p a)) (hb : c ∈ frontier (region q b))
    (ht : c ∈ frontier (region r t)) :
    p = q ∨ p = r ∨ q = r := by
  obtain ⟨l,z,hl,_,hz,hs⟩ := edge_label h ha
  have he : NeutralReturn p c z := ⟨hp,hz.fixed,by rw [hz.mult, hl]⟩
  obtain ⟨_,_,hd⟩ := relative_label hq k hb he
  obtain ⟨_,_,he'⟩ := relative_label hr g ht he
  exact three_labels (label_at_mark hs hz.mult) hd he'

end LeanLibrary.ComponentIntersections
