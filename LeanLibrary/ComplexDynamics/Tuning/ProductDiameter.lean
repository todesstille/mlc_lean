module

public import LeanLibrary.ComplexDynamics.Tuning.BoundaryEquivalence

/-! Exact diameter tests on products of roots. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.ReturnLocus LeanLibrary.ParabolicRoots
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.MilnorUniformization
variable {α β : ℝ} {w d : ℂ} {m : ℕ}

open Bornology
namespace Root

variable {P Q : Root} {x y : ℂ} {A : Set ℂ}

/-- The entire marked parameter locus in root notation, including
the identity factor and with no connected-component selection. -/
def locus (P : Root) : Set ℂ := {x | ∃ d ∈ mandelbrotSet, P.Acts x d}

@[simp] theorem cusp_locus : cusp.locus = mandelbrotSet := by
  ext
  simp [locus]

theorem locus_eq (P : Root) (hw : WakeData α β m P.point) :
    P.locus = returnLocus α β m P.point := by
  ext x
  constructor
  · rintro ⟨_,_,h⟩
    exact ((P.wake_action hw).mp h).source hw
  intro h
  obtain ⟨y,hy,he⟩ := exists_parameter hw h
  exact ⟨y,hy,(P.wake_action hw).mpr he⟩

theorem locus_compact (P : Root) : IsCompact P.locus := by
  by_cases hn : P = cusp
  · rw [hn,cusp_locus]
    exact isCompact_mandelbrotSet
  rw [P.locus_eq (frame hn).wake]
  exact (return_locus_compact (frame hn).wake).1

theorem locus_frontier (P : Root) :
    frontier P.locus = P.locus ∩ frontier mandelbrotSet := by
  by_cases hn : P = cusp
  · rw [hn,cusp_locus,inter_eq_self_of_subset_right isClosed_mandelbrotSet.frontier_subset]
  rw [P.locus_eq (frame hn).wake]
  exact return_frontier (frame hn).wake

local notation "Edge" => (frontier mandelbrotSet)

def atBoundary (P : Root) : Edge → ℂ := Subtype.val ∘ P.onFrontier

theorem range_atBoundary (P : Root) :
    range P.atBoundary = frontier P.locus := by
  rw [P.locus_frontier]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨⟨y,isClosed_mandelbrotSet.frontier_subset y.property,P.onFrontier_spec y⟩,
      (P.onFrontier y).property⟩
  rintro ⟨⟨y,_,he⟩,hx⟩
  exact ⟨⟨y,acts_frontier hx he⟩,congrArg Subtype.val
    ((P.onFrontier_iff _ ⟨x,hx⟩).mpr he)⟩

/-- All roots with a prescribed left factor are dense in the boundary
of the associated locus. -/
theorem closure_products (P : Root) :
    closure (range fun Q => (P.tune Q).point) = frontier P.locus := by
  let r : Root → Edge := fun R => ⟨R.point,root_enters_frontier R.parabolic⟩
  have hd : DenseRange r := by
    intro x
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image,← range_comp,
      show (Subtype.val ∘ r) = point from rfl,closure_roots]
    exact x.property
  have he : (fun Q => (P.tune Q).point) = P.atBoundary ∘ r :=
    funext fun Q => (P.onFrontier_root Q).symm
  have hp : Continuous P.atBoundary := continuous_subtype_val.comp P.continuous_onFrontier
  rw [he,range_comp]
  apply subset_antisymm (closure_minimal (by rw [← P.range_atBoundary]; exact image_subset_range _ _)
    isClosed_frontier)
  rw [← P.range_atBoundary]
  rintro _ ⟨x,rfl⟩
  exact image_closure_subset_closure_image hp ⟨x,hd x,rfl⟩

theorem diam_frontier (h : IsCompact A) : diam A = diam (frontier A) := by
  have hi := h.isClosed.frontier_subset
  have step (x : ℂ) {y : ℂ} (hy : y ∈ A)
      (hh : ∀ z ∈ frontier A, dist z x ≤ diam (frontier A)) : dist y x ≤ diam (frontier A) := by
    simp only [dist_eq_norm] at hh ⊢
    exact norm_le_of_forall_mem_frontier_norm_le h.isBounded
      (Differentiable.diffContOnCl (f:=fun z : ℂ => z - x) (by fun_prop)) hh (subset_closure hy)
  refine le_antisymm (diam_le_of_forall_dist_le diam_nonneg ?_) (diam_mono hi h.isBounded)
  intro x hx y hy
  apply step y hx
  intro z hz
  rw [dist_comm]
  exact step z hy fun w hw => dist_le_diam_of_mem (h.isBounded.subset hi) hw hz

/-- Exact diameter of the full locus from just the countable multiplication
table. There is no distortion constant in this identity. -/
theorem diam_products (P : Root) :
    diam P.locus = diam (range fun Q => (P.tune Q).point) := by
  rw [diam_frontier P.locus_compact,← closure_products,diam_closure]

theorem products_le (P : Root) {r : ℝ} (hr : 0 ≤ r) :
    diam P.locus ≤ r ↔ ∀ Q R, dist (P.tune Q).point (P.tune R).point ≤ r := by
  rw [P.diam_products]
  constructor
  · have hb : IsBounded (range fun Q => (P.tune Q).point) :=
      isCompact_mandelbrotSet.isBounded.subset (by
        rintro _ ⟨Q,rfl⟩
        exact isClosed_mandelbrotSet.frontier_subset (root_enters_frontier (P.tune Q).parabolic))
    exact fun h Q R => (dist_le_diam_of_mem hb (mem_range_self Q) (mem_range_self R)).trans h
  intro h
  apply diam_le_of_forall_dist_le hr
  rintro _ ⟨Q,rfl⟩ _ ⟨R,rfl⟩
  exact h Q R

theorem product_shrinking {ι : Type*} {l : Filter ι} (P : Root) (Q : ι → Root) :
    Tendsto (fun i => diam (P.tune (Q i)).locus) l (𝓝 0) ↔
      Tendsto (fun i => diam (Q i).locus) l (𝓝 0) := by
  let _ : CompactSpace Edge := isCompact_iff_compactSpace.mp
    (isCompact_mandelbrotSet.of_isClosed_subset isClosed_frontier
      isClosed_mandelbrotSet.frontier_subset)
  let _ : CompactSpace (range P.onFrontier) := isCompact_iff_compactSpace.mp
    (isCompact_range P.continuous_onFrontier)
  let T := P.closedEmbedding_onFrontier.isEmbedding.toHomeomorph
  let r : Root → Edge := fun R => ⟨R.point,root_enters_frontier R.parabolic⟩
  have he (A B : Root) : P.onFrontier (r (A.tune B)) = r ((P.tune A).tune B) := by
    rw [tune_assoc]
    exact Subtype.ext (P.onFrontier_root _)
  have he' (A B : Root) : T (r (A.tune B)) =
      (⟨r ((P.tune A).tune B),_,he A B⟩ : range P.onFrontier) := Subtype.ext (he A B)
  simp only [Metric.tendsto_nhds,Real.dist_eq,sub_zero,abs_of_nonneg diam_nonneg]
  constructor
  · intro h ε hε
    obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous T.symm.continuous) _ (half_pos hε)
    filter_upwards [h δ hδ] with i hi
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply ((Q i).products_le (half_pos hε).le).mpr
    intro A B
    have hh := ((P.tune (Q i)).products_le diam_nonneg).mp le_rfl A B
    have hd : dist (T (r ((Q i).tune A))) (T (r ((Q i).tune B))) < δ := by
      rw [he',he']
      exact hh.trans_lt hi
    have hb := hu hd
    rw [T.symm_apply_apply,T.symm_apply_apply] at hb
    exact hb.le
  intro h ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous P.continuous_onFrontier) _ (half_pos hε)
  filter_upwards [h δ hδ] with i hi
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply ((P.tune (Q i)).products_le (half_pos hε).le).mpr
  intro A B
  have hh := ((Q i).products_le diam_nonneg).mp le_rfl A B
  have hb := hu (a:=r ((Q i).tune A)) (b:=r ((Q i).tune B)) (hh.trans_lt hi)
  rw [he,he] at hb
  exact hb.le

end Root

end LeanLibrary.Tuning
