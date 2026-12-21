module

public import LeanLibrary.ComplexDynamics.SheetPacking.NarrowSum

/-! SheetPacking — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetPacking






open Complex Function Set Filter Metric MeasureTheory TauCeti Topology
open LeanLibrary.CanonicalRays LeanLibrary.ExteriorPolygon LeanLibrary.PeriodTiles
open LeanLibrary.PeriodExtension LeanLibrary.PeriodDefect LeanLibrary.StabilizedBranches
open LeanLibrary.ExteriorSheets LeanLibrary.SheetGerms LeanLibrary.BinarySheetShift
open LeanLibrary.OrderedExteriorLift LeanLibrary.HalfPlaneSheets
variable {e M x y w z : ℂ} {p m n : ℕ} {V : ℂ → ℂ} {K : Set ℂ}
local notation "𝓕" => Family e p M V (seriesAt e)
variable (A : Atlas e p M V (seriesAt e))

variable {g : ℂ → ℝ}

theorem narrow_real (hg : LocallyIntegrable g)
    (hr : ∀ k, ∀ᵐ z : ℂ, g (z + shift M k) = g z)
    (hk : IsCompact K) (h : Narrow K) :
    Summable (fun d => ∫ z in A.map d '' K, g z) := by
  have hc : LocallyIntegrable (fun z => (g z : ℂ)) :=
    locallyIntegrable_iff.mpr fun _ hu => (hg.integrableOn_isCompact hu).ofReal
  have hh := narrow_sum A hc (fun k => (hr k).mono (fun _ hz =>
    congrArg Complex.ofReal hz)) hk h
  simpa only [integral_complex_ofReal,Complex.reCLM_apply,ofReal_re] using
    Complex.reCLM.summable hh

theorem union_estimate {S T : Set ℂ} (hg : LocallyIntegrable g) (hn : ∀ z, 0 ≤ g z)
    (hs : IsCompact S) (ht : IsCompact T) :
    (∫ z in S ∪ T, g z) ≤ (∫ z in S, g z) + ∫ z in T, g z := by
  have hi := hg.integrableOn_isCompact ht
  rw [← Set.union_sdiff_self (s:=S) (t:=T),setIntegral_union disjoint_sdiff_right
    (ht.measurableSet.diff hs.measurableSet) (hg.integrableOn_isCompact hs)
    (hi.mono_set sdiff_subset)]
  exact add_le_add le_rfl (setIntegral_mono_set hi (Eventually.of_forall hn)
    (Eventually.of_forall (fun _ hz => hz.1)))

/-- No global bound on the overlap multiplicity is needed.
Each compact window has a finite cover by injective patches. -/
theorem sum (hg : LocallyIntegrable g) (hn : ∀ z, 0 ≤ g z)
    (hr : ∀ k, ∀ᵐ z : ℂ, g (z + shift M k) = g z)
    (hk : IsCompact K) (hp : K ⊆ half) :
    Summable (fun d => ∫ z in A.map d '' K, g z) := by
  let P (s : Set ℂ) := ∃ T : Set ℂ, s ⊆ T ∧ IsCompact T ∧ T ⊆ half ∧
    Summable (fun d => ∫ z in A.map d '' T, g z)
  have he : P ∅ := ⟨∅,Subset.rfl,isCompact_empty,empty_subset _,by simp⟩
  have hm : ∀ ⦃s t : Set ℂ⦄, s ⊆ t → P t → P s := by
    rintro s t hs ⟨T,ht,hT⟩
    exact ⟨T,hs.trans ht,hT⟩
  have hu : ∀ ⦃s t : Set ℂ⦄, P s → P t → P (s ∪ t) := by
    rintro s t ⟨S,hs,hS,hpS,h₁⟩ ⟨T,ht,hT,hpT,h₂⟩
    refine ⟨S ∪ T,union_subset_union hs ht,hS.union hT,union_subset hpS hpT,?_⟩
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg hn) _ (h₁.add h₂)
    intro d
    rw [image_union]
    exact union_estimate hg hn (image_compact A hS hpS d) (image_compact A hT hpT d)
  have hl (x) (hx : x ∈ K) : ∃ t ∈ 𝓝[K] x, P t :=
    ⟨closedBall x (radius x),mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ (positive (hp hx))),
      _,Subset.rfl,isCompact_closedBall _ _,(narrow_ball (hp hx)).inside,
      narrow_real A hg hr (isCompact_closedBall _ _) (narrow_ball (hp hx))⟩
  obtain ⟨T,hs,hT,hpT,hh⟩ := hk.induction_on (p:=P) he hm hu hl
  apply Summable.of_nonneg_of_le (fun _ => integral_nonneg hn) _ hh
  intro d
  exact setIntegral_mono_set (hg.integrableOn_isCompact (image_compact A hT hpT d))
    (Eventually.of_forall hn) (Eventually.of_forall (fun _ hz => image_mono hs hz))

end LeanLibrary.SheetPacking
