module

public import LeanLibrary.ComplexDynamics.FullSheetOscillation.Local

/-! FullSheetOscillation — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FullSheetOscillation









open Complex Function Set Filter Metric MeasureTheory TauCeti Topology
open LeanLibrary.CanonicalRays LeanLibrary.ExteriorPolygon LeanLibrary.PeriodTiles
open LeanLibrary.PeriodExtension LeanLibrary.PeriodDefect LeanLibrary.StabilizedBranches
open LeanLibrary.ExteriorSheets LeanLibrary.BinarySheetShift
open LeanLibrary.OrderedExteriorLift LeanLibrary.HalfPlaneSheets
open LeanLibrary.LiftSmoothing LeanLibrary.WindowSlices LeanLibrary.SchlichtDiskBounds
variable {e M L x y w z : ℂ} {p m n : ℕ} {V : ℂ → ℂ} {K : Set ℂ}
variable {a b c d δ : ℝ} {Y : ℂ ≃ₜ ℂ} {E : ℂ → ℂ →L[ℝ] ℂ}
local notation "𝓕" => Family e p M V (seriesAt e)
variable (A : Atlas e p M V (seriesAt e))

open LeanLibrary.CompactSheetCosts
open LeanLibrary.LayerDistortion

theorem radius_bound (hM : 0 < M.re) (hy : Deck Y M L) {C : ℝ} (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, dist x y ≤ C → dist (Y x) (Y y) ≤ B := by
  obtain ⟨r,hr⟩ := (TileMeans.tile_bounded M).subset_closedBall 0
  have hb := ((isCompact_closedBall (0:ℂ) (C+r)).image Y.continuous).isBounded
  refine ⟨diam (Y '' closedBall (0:ℂ) (C+r)),diam_nonneg,fun x y hxy => ?_⟩
  obtain ⟨k,hk,_⟩ := locate hM y
  let z := x-shift M k
  let w := y-shift M k
  have he : dist z w = dist x y := dist_sub_right _ _ _
  have hw : w ∈ closedBall (0:ℂ) r := hr hk
  have hz : z ∈ closedBall (0:ℂ) (C+r) := mem_closedBall.mpr
    ((dist_triangle _ w _).trans (add_le_add (he.le.trans hxy) (mem_closedBall.mp hw)))
  have ht := dist_le_diam_of_mem hb (mem_image_of_mem Y hz)
    (mem_image_of_mem Y (closedBall_subset_closedBall (le_add_of_nonneg_left hc) hw))
  have hh : dist (Y x) (Y y) = dist (Y z) (Y w) := by
    have hg (u : ℂ) : Y (u-shift M k)+shift L k = Y u := by
      rw [← deck_shift hy,sub_add_cancel]
    rw [← dist_add_right (Y z) (Y w) (shift L k)]
    exact congrArg₂ dist (hg x).symm (hg y).symm
  exact hh.le.trans ht

theorem uniform (hk : IsCompact K) (hp : K ⊆ half) (hy : Deck Y M L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : 𝓕), ∀ x ∈ K, ∀ y ∈ K,
      dist (Y (A.map i x)) (Y (A.map i y)) ≤ C := by
  rcases K.eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact ⟨0,le_rfl,by simp [h]⟩
  obtain ⟨a,b,c,d,δ,ha,hδ,hi⟩ := enclose hk hp
  have hh := hi.trans (inside hδ)
  obtain ⟨C,hC,hc⟩ := size A ha (hh hx)
  obtain ⟨B,hB,hb⟩ := radius_bound (SheetAddresses.expanding A) hy hC
  exact ⟨B,hB,fun i y h₁ z h₂ => hb _ _ (hc i y (hh h₁) z (hh h₂))⟩

end LeanLibrary.FullSheetOscillation
