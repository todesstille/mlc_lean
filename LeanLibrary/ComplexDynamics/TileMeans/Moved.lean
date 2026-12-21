module

public import LeanLibrary.ComplexDynamics.PeriodIntegrals.Result

/-! Part I §7. Translation invariance of the integral and its interaction with smoothing. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TileMeans

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
open LeanLibrary.PeriodExtension
variable {M L z w : ℂ} {F : ℂ → ℂ} {k j : ℤ × ℤ} {s : Set ℂ}
variable {ι : Type*} {D : ι → Set ℂ}

open LeanLibrary.PeriodTiles
variable {A : ℂ ≃ₜ ℂ} {B : ℂ → ℂ}

open LeanLibrary.PeriodIntegrals

open TopologicalSpace TauCeti
variable {u : ℂ → ℝ} {a : ℂ}

/-- Translating the half-open fundamental rectangle preserves a
single representative of every lattice class. -/
def moved (M a : ℂ) := (fun z => z-a) ⁻¹' tile M

theorem moved_measurable (M a : ℂ) : MeasurableSet (moved M a) :=
  (measurable_tile M).preimage (measurable_id.sub_const _)

theorem tile_bounded (M : ℂ) : Bornology.IsBounded (tile M) := by
  apply (show Bornology.IsBounded (closedBall (0:ℂ) (M.re+2*Real.pi)) from isBounded_closedBall).subset
  intro z hz
  rw [mem_closedBall_zero_iff]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [abs_of_nonneg hz.1.1,abs_of_nonneg hz.2.1]
  exact add_le_add hz.1.2.le hz.2.2.le

theorem moved_bounded (M a : ℂ) : Bornology.IsBounded (moved M a) := by
  have he : moved M a ⊆ (fun z => z+a) '' tile M :=
    fun z hz => ⟨z-a,hz,sub_add_cancel _ _⟩
  exact ((isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_closure,(tile_bounded M).closure⟩).image
    (continuous_id.add (continuous_const (y:=a)))).isBounded.subset
      (he.trans (image_mono subset_closure))

theorem local_on {E : Type*} [NormedAddCommGroup E] {G : ℂ → E}
    (h : LocallyIntegrable G) (hs : Bornology.IsBounded s) : IntegrableOn G s :=
  (h.integrableOn_isCompact (isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hs.closure⟩)).mono_set subset_closure

theorem moved_separate (hM : 0 < M.re) (a : ℂ) :
    Separate M (fun _ : Unit => moved M a) := by
  intro i j z k hi hj
  change z-a ∈ tile M at hi
  change z+shift M k-a ∈ tile M at hj
  refine ⟨Subsingleton.elim _ _,(locate hM (z+shift M k-a)).unique ?_ ?_⟩
  · rwa [show z+shift M k-a-shift M k = z-a by abel]
  · rwa [shift_zero,sub_zero]

theorem moved_sheet (hM : 0 < M.re) (a : ℂ) : sheet M (moved M a) = tile M := by
  ext z
  rw [mem_sheet]
  exact ⟨And.left,fun hz => by
    obtain ⟨k,hk,_⟩ := locate hM (z-a)
    refine ⟨hz,0-k,?_⟩
    change z+shift M (0-k)-a ∈ tile M
    rwa [shift_sub,shift_zero,show z+(0-shift M k)-a = z-a-shift M k by abel]⟩

theorem preimage_moved (M a : ℂ) : (fun z => z+a) ⁻¹' moved M a = tile M := by
  ext z
  simp only [moved,mem_preimage,add_sub_cancel_right]

end LeanLibrary.TileMeans
