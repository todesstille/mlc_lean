module

public import LeanLibrary.ComplexDynamics.OrbitComparison.Margins

/-! Comparison after alignment of the critical mark over an expanding strip. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OrbitComparison

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {f h Y X W Z : ℂ → ℂ} {z w a t : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

/-- Once a comparison accuracy has been chosen, its cost in horizontal width
is additive. The entire vertical line is retained at each real coordinate. -/
theorem long_comparison (J : ℕ) (D R : ℝ) (he : 0 < ε) :
    ∃ C > 0, ∃ L : ℕ, ∃ r > 0, ∀ {f a N X W Z t ρ}, f ∈ baseClass → a ∈ ball (0:ℂ) r →
      L ≤ N → (N:ℝ)+C ≤ a⁻¹.re → Passage f a D R ρ W →
      Long f a D N X (projected f a W N) → Mark f a (projected f a W N) N J t →
      Parametrization f Z → MapsTo (projected f a W N) (wide N) localDisk →
      ∀ z ∈ band (N+1-(J:ℝ)), ‖delta (projected f a W N) Z t J z‖ < ε := by
  let δ := ε/2
  have hd : 0 < δ := half_pos he
  let A := max D (exclusion δ)
  let B := max (3 / δ) (4*A+2)
  obtain ⟨L,r,hr,hf⟩ := band_comparison J D R B he
  refine ⟨max (reserve R D) (max (reserve R A) (512*A)),
    (reserve_pos R D).trans_le (le_max_left _ _),L,min r (δ/240),lt_min hr (by positivity),?_⟩
  intro f a N X W Z t ρ h ha hN hw p l m hZ hb z hz
  rw [add_comm,← le_sub_iff_add_le] at hw
  obtain ⟨hw1,hw2,hw3⟩ := (show reserve R D ≤ a⁻¹.re-N ∧ reserve R A ≤ a⁻¹.re-N ∧
    512*A ≤ a⁻¹.re-N by simpa only [max_le_iff] using hw)
  have ht : (N:ℝ)+reserve R D ≤ a⁻¹.re := by linarith
  rcases le_or_gt z.re B with hz'|hz'
  · exact hf h (ball_subset_ball (min_le_left _ _) ha) hN ht p l m hZ hb z ⟨hz.1,hz'⟩
  obtain ⟨hx,hy⟩ := max_lt_iff.mp hz'
  have hu : (J:ℝ)+z.re ≤ N+1 := by linarith [hz.2]
  have hwz := inside m (show 0 ≤ z.re from zero_le_one.trans (show 1 ≤ z.re from hz.1)) hu
  have hl := physical_core hZ J hz.1 hd hx.le
  have hs := (mem_ball_zero_iff.mp ha).le.trans (min_le_right _ _)
  have hv := projected_core p hwz hd hs (le_max_left D (exclusion δ)) (le_max_right _ _)
    (by linarith [Nat.cast_nonneg (α := ℝ) N]) ht (by linarith)
    (by linarith [deep_index m hz.1 hu])
  unfold delta
  refine (norm_sub_le _ _).trans_lt ?_
  unfold δ at hl hv
  linarith

end LeanLibrary.OrbitComparison
