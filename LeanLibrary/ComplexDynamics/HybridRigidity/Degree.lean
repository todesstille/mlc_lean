module

public import LeanLibrary.ComplexDynamics.HybridRigidity.Uniqueness
import Mathlib.Topology.Separation.Connected
import LeanLibrary.ComplexDynamics.CenterPolynomial.Cardinality

/-! The degree is detected by the topological data of the two charts alone. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HybridRigidity

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal Topology

variable {V U W : Opens ℂ} {f g : ℂ → ℂ} {D A : ℂ → ℂ →L[ℝ] ℂ}

open Polynomial
open scoped Polynomial
variable {P Q : ℂ[X]} {H : ℂ → ℂ} {p : ℂ → ℂ} {K : Set ℂ}
  {F G : OpenPartialHomeomorph ℂ ℂ}

/-- An injective semiconjugacy on the filled set bounds the degree from
below in the target. Neither a neighborhood nor a derivative of H is used. -/
theorem degree_le (hp : 2 ≤ P.natDegree) (hq : 2 ≤ Q.natDegree)
    (hc : IsConnected P.filledJuliaSet) (hi : InjOn H P.filledJuliaSet)
    (he : ∀ z ∈ P.filledJuliaSet, H (P.eval z) = Q.eval (H z)) :
    P.natDegree ≤ Q.natDegree := by
  classical
  obtain ⟨x,hx⟩ := hc.nonempty
  obtain ⟨y,hy,hxy⟩ := filled_other hp x hx
  have hn := hc.isPreconnected.infinite_of_nontrivial ⟨y,hy,x,hx,hxy⟩
  have hd : derivative P ≠ 0 := by
    intro h
    have hh := natDegree_derivative P
    rw [h,natDegree_zero] at hh
    omega
  obtain ⟨a,ha,hr⟩ := hn.exists_notMem_finite ((finite_setOfPred_isRoot hd).image
    (fun z => P.eval z))
  have hne {R : ℂ[X]} (h : 2 ≤ R.natDegree) (b : ℂ) : R - C b ≠ 0 := by
    intro h'
    rw [← natDegree_sub_C (a := b),h',natDegree_zero] at h
    omega
  have hroot (z : ℂ) (hz : (P - C a).eval z = 0) : P.eval z = a := by
    simpa only [eval_sub,eval_C,sub_eq_zero] using hz
  have hs : {z | (P - C a).eval z = 0} ⊆ P.filledJuliaSet :=
    fun z hz => (eval_mem _ _).mp ((hroot z hz).symm ▸ ha)
  obtain ⟨_,hcard⟩ := LeanLibrary.CenterPolynomial.simple_polynomial_card (hne hp a)
    (fun z hz h => hr ⟨z,by simpa only [mem_ofPred_eq,IsRoot.def,derivative_sub,derivative_C,sub_zero] using h,
      hroot z hz⟩)
  rw [natDegree_sub_C] at hcard
  let T := (Q - C (H a)).roots.toFinset
  have hm : MapsTo H {z | (P - C a).eval z = 0} (T : Set ℂ) := by
    intro z hz
    simp only [T,Finset.mem_coe,Multiset.mem_toFinset,mem_roots (hne hq _),
      IsRoot.def,eval_sub,eval_C,sub_eq_zero,← he z (hs hz),hroot z hz]
  have hh := ncard_le_ncard_of_injOn H (fun _ hz => hm hz) (hi.mono hs) T.finite_toSet
  rw [hcard,ncard_coe_finset] at hh
  exact hh.trans (by
    rw [← natDegree_sub_C (p:=Q) (a:=H a)]
    exact (Multiset.toFinset_card_le _).trans (card_roots' _))

theorem Chart.degree_le (h : Chart p K P F) (h' : Chart p K Q G)
    (hp : 2 ≤ P.natDegree) (hq : 2 ≤ Q.natDegree) (hk : IsConnected K) :
    P.natDegree ≤ Q.natDegree := by
  have hm : MapsTo F.symm P.filledJuliaSet K :=
    fun z hz => (h.inverse_mem (h.target hz)).mpr hz
  refine HybridRigidity.degree_le hp hq (h.connected hk)
    ((G.injOn.mono h'.domain).comp (F.symm.injOn.mono h.target) hm) ?_
  obtain ⟨U,_,hu,_,hpu,he⟩ := h.conjugates
  obtain ⟨W,_,hw,_,_,he'⟩ := h'.conjugates
  intro z hz
  have hz' := he _ (hu (hm hz))
  rw [F.right_inv (h.target hz)] at hz'
  rw [comp_apply,← hz',F.left_inv (hpu (hu (hm hz))),he' _ (hw (hm hz))]
  rfl

theorem Chart.degree_eq (h : Chart p K P F) (h' : Chart p K Q G)
    (hp : 2 ≤ P.natDegree) (hq : 2 ≤ Q.natDegree) (hk : IsConnected K) :
    P.natDegree = Q.natDegree :=
  le_antisymm (h.degree_le h' hp hq hk) (h'.degree_le h hq hp hk)

/-- Even the common degree need not be provided. -/
theorem straightening_rigidity (hp : 2 ≤ P.natDegree) (hq : 2 ≤ Q.natDegree)
    (hk : IsConnected K) (hF : HybridStraightening p K P F) (hG : HybridStraightening p K Q G) :
    ∃ a b : ℂ, P.IsLinearConjugacy Q a b ∧ ∀ z ∈ K, G z = a * F z + b :=
  straightening_unique hp rfl (hG.toChart.degree_eq hF.toChart hq hp hk) hk hF hG

end LeanLibrary.HybridRigidity
