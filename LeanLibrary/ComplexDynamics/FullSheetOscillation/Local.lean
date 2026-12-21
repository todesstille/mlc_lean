module

public import LeanLibrary.ComplexDynamics.CompactSheetCosts.Result

/-! Uniform bounded oscillation of lifted coordinates on compact windows. -/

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

theorem size (ha : 0 < a) (hx : x ∈ window a b c d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : 𝓕), ∀ y ∈ window a b c d, ∀ z ∈ window a b c d,
      dist (A.map i y) (A.map i z) ≤ C := by
  let _ : Countable 𝓕 := ExteriorSheets.countable A.chart A.critical A.linear rfl
  have hh := in_half ha hx
  let r := min a (SheetPacking.radius x)
  have hr : 0 < r := lt_min ha (SheetPacking.positive hh)
  have hg (i : 𝓕) (u) (hu : u ∈ window a b c d) : Disk (A.map i) u r := by
    have hs := ExteriorPiece.in_upper ((min_le_left _ _ : r ≤ a).trans (mem.mp hu).1.1)
    exact ⟨hr,(A.full i).sheet.analytic.mono hs,(A.full i).inj.mono hs⟩
  have hp : Separate M (fun i => LayerDistortion.patch (A.map i) x r) := by
    have hs := SheetPacking.packed A (SheetPacking.narrow_ball hh)
    have hsub (i : 𝓕) := (covered (hg i x hx)).trans
      (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_right ..))))
    exact fun {i j _ _} hi hj => hs (hsub i hi) (hsub j hj)
  obtain ⟨hs,ht⟩ := hp.area_bound (SheetAddresses.expanding A) (fun _ => measurableSet_ball)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (diam (window a b c d)/(r/2)) (by norm_num : (1:ℝ)<2)
  have hdist (y) (hy : y ∈ window a b c d) : dist x y ≤ 2^n*(r/2) :=
    (dist_le_diam_of_mem (compact ..).isBounded hx hy).trans ((div_lt_iff₀ (half_pos hr)).mp hn).le
  refine ⟨√(cost n*(2*Real.pi*M.re)),Real.sqrt_nonneg _,fun i y hy z hz => ?_⟩
  obtain ⟨hb,he⟩ := LayerDistortion.diameter (CompactSheetCosts.convex ..) (hg i) hx hdist
  have hv := (hs.le_tsum i (fun _ _ => area_nonneg _)).trans ht
  exact (dist_le_diam_of_mem hb (mem_image_of_mem _ hy) (mem_image_of_mem _ hz)).trans
    (Real.le_sqrt_of_sq_le (he.trans (mul_le_mul_of_nonneg_left hv (cost_pos _).le)))

end LeanLibrary.FullSheetOscillation
