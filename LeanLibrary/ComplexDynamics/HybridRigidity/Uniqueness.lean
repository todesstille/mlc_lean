module

public import LeanLibrary.ComplexDynamics.HybridRigidity.Charts

/-! Uniqueness in the straightening theorem, with agreement of the two charts up to the affine conjugacy. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HybridRigidity

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal Topology

variable {V U W : Opens ℂ} {f g : ℂ → ℂ} {D A : ℂ → ℂ →L[ℝ] ℂ}

open Polynomial
open scoped Polynomial

/-- Analytic data for a hybrid straightening germ. Positive orientation
is expressed by a continuous logarithm of the difference quotient.
The inverse is locally Sobolev with the a.e. bounded-distortion inequality.
We only need the forward map in W¹², conformal a.e. on the filled set. -/
structure HybridStraightening (p : ℂ → ℂ) (K : Set ℂ) (P : ℂ[X])
    (F : OpenPartialHomeomorph ℂ ℂ) : Prop extends Chart p K P F where
  positive : ∀ x ∈ K, DirectAt F K x
  trace : TraceOn K F
  inverseQC : QCOn P.filledJuliaSet F.symm

variable {p : ℂ → ℂ} {K : Set ℂ} {P Q : ℂ[X]} {F G : OpenPartialHomeomorph ℂ ℂ}
  {x : ℂ} {d : ℕ} {c c' : ℂ}

/-- One orientation test per chart at a common anchor suffices.
Only the first inverse is used analytically. -/
theorem unique_of_anchor (hd : 2 ≤ d) (hp : P.natDegree = d) (hq : Q.natDegree = d)
    (hk : IsConnected K) (hF : Chart p K P F) (hG : Chart p K Q G)
    (ta : TraceOn K F) (tb : TraceOn K G) (hqc : QCOn P.filledJuliaSet F.symm)
    (hx : x ∈ K) (ht : DirectAt F K x) (ht' : DirectAt G K x) :
    ∃ a b : ℂ, P.IsLinearConjugacy Q a b ∧ ∀ z ∈ K, G z = a * F z + b := by
  obtain ⟨O,ho,hi,he⟩ := transition_direct hF hx ht ht'
  have hg := compare_charts hF hG (hp ▸ hd : 2 ≤ P.natDegree) ta tb hqc ho hi he
  obtain ⟨a,b,hab,heq⟩ := hybrid_rigidity hd hp hq (hF.connected hk) (hG.connected hk) hg
  refine ⟨a,b,hab,fun z hz => ?_⟩
  have hh := heq (show F z ∈ P.filledJuliaSet from hF.filled_image ▸ mem_image_of_mem F hz)
  simpa only [comp_apply,F.left_inv (hF.domain hz)] using hh.symm

/-- Douady–Hubbard, Theorem 1(b), for two local hybrid straightening
charts of the same degree. No regularity of the filled-set boundary. -/
theorem straightening_unique (hd : 2 ≤ d) (hp : P.natDegree = d) (hq : Q.natDegree = d)
    (hk : IsConnected K) (hF : HybridStraightening p K P F) (hG : HybridStraightening p K Q G) :
    ∃ a b : ℂ, P.IsLinearConjugacy Q a b ∧ ∀ z ∈ K, G z = a * F z + b := by
  obtain ⟨x,hx⟩ := hk.nonempty
  exact unique_of_anchor hd hp hq hk hF.toChart hG.toChart hF.trace hG.trace hF.inverseQC
    hx (hF.positive x hx) (hG.positive x hx)

theorem quadratic_unique (hk : IsConnected K)
    (hF : HybridStraightening p K (quadraticPoly c) F)
    (hG : HybridStraightening p K (quadraticPoly c') G) :
    c = c' ∧ EqOn F G K := by
  obtain ⟨a,b,hab,he⟩ := straightening_unique le_rfl (natDegree_quadraticPoly c)
    (natDegree_quadraticPoly c') hk hF hG
  obtain ⟨hc,rfl,rfl⟩ := quadratic_affine hab
  exact ⟨hc,fun z hz => by simpa using (he z hz).symm⟩

end LeanLibrary.HybridRigidity
