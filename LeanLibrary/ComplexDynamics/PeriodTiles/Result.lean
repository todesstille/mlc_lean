module

public import LeanLibrary.ComplexDynamics.PeriodTiles.Pieces

/-! PeriodTiles — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodTiles

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
open LeanLibrary.PeriodExtension
variable {M L z w : ℂ} {F : ℂ → ℂ} {k j : ℤ × ℤ} {s : Set ℂ}
variable {ι : Type*} {D : ι → Set ℂ}

/-- Distinct cells are disjoint modulo the period lattice. For a single
cell the same assertion excludes all nontrivial self-overlaps. -/
def Separate (M : ℂ) (D : ι → Set ℂ) : Prop :=
  ∀ ⦃i j : ι⦄ ⦃z : ℂ⦄ ⦃k : ℤ × ℤ⦄, z ∈ D i → z + shift M k ∈ D j → i = j ∧ k = 0

theorem Separate.transport (h : Separate M D) (hf : Deck F M L) (hi : Injective F) :
    Separate L (fun i => F '' D i) := by
  rintro i j _ k ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
  have hh := hi (he.trans (deck_shift hf k z).symm)
  exact h hz (hh ▸ hw)

theorem Separate.pieces (h : Separate M D) :
    Pairwise fun p q : ι × (ℤ × ℤ) =>
      Disjoint (projected M (D p.1) p.2) (projected M (D q.1) q.2) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ hn
  refine Set.disjoint_left.mpr fun z hz hw => ?_
  have hi := (in_projection.mp hz).2
  have hj := (in_projection.mp hw).2
  have he := h (k:=l-k) hi (j:=j) (by
    rw [shift_sub,show z + shift M k + (shift M l - shift M k) = z + shift M l by abel]
    exact hj)
  exact hn (Prod.ext he.1 (sub_eq_zero.mp he.2).symm)

variable [Countable ι]

theorem Separate.volume_bound (h : Separate M D) (hM : 0 < M.re)
    (hd : ∀ i, MeasurableSet (D i)) :
    ∑' i, volume (D i) ≤ ENNReal.ofReal (2*Real.pi*M.re) := by
  have he := measure_iUnion (μ:=volume) h.pieces (fun p => projected_measurable (hd p.1) M p.2)
  rw [tsum_prod (f := fun i k => volume (projected M (D i) k))] at he
  rw [← volume_tile]
  calc
    _ = ∑' i, ∑' k, volume (projected M (D i) k) :=
      tsum_congr fun i => decompose hM (hd i)
    _ ≤ _ := by
      rw [← he]
      exact measure_mono (iUnion_subset fun _ _ hz => (in_projection.mp hz).1)

def area (s : Set ℂ) := (volume s).toReal

theorem area_nonneg (s : Set ℂ) : 0 ≤ area s := ENNReal.toReal_nonneg

theorem Separate.area_bound (h : Separate M D) (hM : 0 < M.re)
    (hd : ∀ i, MeasurableSet (D i)) :
    Summable (fun i => area (D i)) ∧ ∑' i, area (D i) ≤ 2*Real.pi*M.re := by
  have ht := h.volume_bound hM hd
  have hn := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
  have hf (i : ι) : volume (D i) ≠ ∞ :=
    ne_top_of_le_ne_top hn (le_tsum (fun i => volume (D i)) i)
  have he := ENNReal.toReal_le_of_le_ofReal (by positivity) ht
  rw [ENNReal.tsum_toReal_eq hf] at he
  exact ⟨ENNReal.summable_toReal hn,he⟩

/-- Part I, (areas). No orbit-length factor. -/
theorem paired_areas {A : ℂ ≃ₜ ℂ} (h : Separate M D) (g : Deck A M L)
    (hM : 0 < M.re) (hL : 0 < L.re) (hd : ∀ i, MeasurableSet (D i)) :
    (Summable (fun i => area (D i)) ∧ ∑' i, area (D i) ≤ 2*Real.pi*M.re) ∧
    (Summable (fun i => area (A '' D i)) ∧ ∑' i, area (A '' D i) ≤ 2*Real.pi*L.re) :=
  ⟨h.area_bound hM hd,(h.transport g A.injective).area_bound hL (fun i =>
    A.toMeasurableEquiv.measurableEmbedding.measurableSet_image' (hd i))⟩

end LeanLibrary.PeriodTiles
