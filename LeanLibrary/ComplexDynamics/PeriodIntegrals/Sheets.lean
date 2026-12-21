module

public import LeanLibrary.ComplexDynamics.PeriodTiles.Result

/-! Part I §§6–7. Integrals on arbitrary lifts, and the sum over sheets. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodIntegrals

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
open LeanLibrary.PeriodExtension
variable {M L z w : ℂ} {F : ℂ → ℂ} {k j : ℤ × ℤ} {s : Set ℂ}
variable {ι : Type*} {D : ι → Set ℂ}

open LeanLibrary.PeriodTiles
variable {A : ℂ ≃ₜ ℂ} {B : ℂ → ℂ}

/-- Periodicity up to equality almost everywhere is sufficient for
weak derivatives. -/
def Repeats (M : ℂ) (B : ℂ → ℂ) :=
  ∀ k, ∀ᵐ z : ℂ, B (z+shift M k) = B z

def sheet (M : ℂ) (s : Set ℂ) := ⋃ k, projected M s k

theorem mem_sheet : z ∈ sheet M s ↔ z ∈ tile M ∧ ∃ k, z + shift M k ∈ s := by
  simp only [sheet,mem_iUnion,in_projection,exists_and_left]

theorem measurable_sheet (hs : MeasurableSet s) (M : ℂ) : MeasurableSet (sheet M s) :=
  MeasurableSet.iUnion (projected_measurable hs M)

theorem disjoint_sheet (h : Separate M D) :
    Pairwise fun i j => Disjoint (sheet M (D i)) (sheet M (D j)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun z hi hj => ?_
  obtain ⟨k,hk⟩ := mem_iUnion.mp hi
  obtain ⟨l,hl⟩ := mem_iUnion.mp hj
  exact Set.disjoint_left.mp (h.pieces (i:=(i,k)) (j:=(j,l))
    (fun e => hij (congrArg Prod.fst e))) hk hl

theorem integrate_shift (hp : Repeats M B) (hs : MeasurableSet s) (k : ℤ × ℤ) :
    (∫ z in projected M s k, B z) = ∫ z in cut M s k, B z := by
  have hm := (measurePreserving_add_right volume (shift M k)).restrict_preimage
    (cut_measurable hs M k)
  rw [← hm.integral_comp (MeasurableEquiv.addRight _).measurableEmbedding B]
  exact integral_congr_ae (ae_restrict_of_ae ((hp k).mono fun _ hz => hz.symm))

theorem integrate_sheet (h : Separate M D) (hM : 0 < M.re) (hp : Repeats M B)
    (ht : IntegrableOn B (tile M)) {i : ι} (hs : MeasurableSet (D i))
    (hb : IntegrableOn B (D i)) :
    (∫ z in sheet M (D i), B z) = ∫ z in D i, B z := by
  have hd : Pairwise fun k j => Disjoint (projected M (D i) k) (projected M (D i) j) :=
    fun k j hkj => h.pieces (i:=(i,k)) (j:=(i,j)) (fun e => hkj (congrArg Prod.snd e))
  have hi : IntegrableOn B (sheet M (D i)) :=
    ht.mono_set fun _ hz => (mem_sheet.mp hz).1
  have he := integral_iUnion (cut_measurable hs M) (disjoint_cut hM _)
    (show IntegrableOn B (⋃ k, cut M (D i) k) by rwa [union_cut hM])
  rw [union_cut hM] at he
  rw [sheet,integral_iUnion (projected_measurable hs M) hd hi,he]
  exact tsum_congr fun k => integrate_shift hp hs k

end LeanLibrary.PeriodIntegrals
