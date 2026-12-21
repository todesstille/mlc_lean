module

public import LeanLibrary.ComplexDynamics.OrbitComparison.Tails

/-! Uniform comparison on an entire strip. -/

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

/-- Closed vertical strip, including both boundary lines. -/
def band (B : ℝ) := {z : ℂ | z ∈ target ∧ z.re ≤ B}

theorem compact_band (B H : ℝ) :
    IsCompact {z : ℂ | z ∈ band B ∧ |z.im| ≤ H} := by
  apply (isCompact_closedBall (0 : ℂ) (B + H)).of_isClosed_subset
  · exact ((isClosed_le continuous_const continuous_re).inter
      (isClosed_le continuous_re continuous_const)).inter
        (isClosed_le continuous_im.abs continuous_const)
  · rintro z ⟨⟨hl,hu⟩,ht⟩
    change 1 ≤ z.re at hl
    rw [mem_closedBall,dist_zero_right]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ z.re)]
    exact add_le_add hu ht

theorem band_comparison (J : ℕ) (D R B : ℝ) (he : 0 < ε) :
    ∃ L : ℕ, ∃ r > 0, ∀ {f a N X W Z t ρ}, f ∈ baseClass → a ∈ ball (0:ℂ) r →
      L ≤ N → (N:ℝ)+reserve R D ≤ a⁻¹.re → Passage f a D R ρ W →
      Long f a D N X (projected f a W N) → Mark f a (projected f a W N) N J t →
      Parametrization f Z → MapsTo (projected f a W N) (wide N) localDisk →
      ∀ z ∈ band B, ‖delta (projected f a W N) Z t J z‖ < ε := by
  let δ := ε/2
  have hd : 0 < δ := half_pos he
  let A := max D (exclusion δ)
  let H := max (3 / δ) (8*(A + (J+B) + 2) + (2*J+1))
  obtain ⟨M,r,hr,hc⟩ := compact_comparison J (compact_band B H)
    (by rintro z ⟨⟨hl,_⟩,_⟩; exact lt_of_lt_of_le zero_lt_one (show 1 ≤ z.re from hl)) he
  obtain ⟨L,hL⟩ := exists_nat_gt (max (J+B) (1024*(A+R+(J+B)+2)))
  refine ⟨max L M,min r (δ/240),lt_min hr (by positivity),?_⟩
  intro f a N X W Z t ρ hf ha hN hw p l m hZ hb z hz
  obtain ⟨hl,hu⟩ := max_le_iff.mp hN
  rcases le_or_gt |z.im| H with ht|ht
  · exact hc hf (ball_subset_ball (min_le_left _ _) ha) hu l m hZ hb z ⟨hz,ht⟩
  have hh : (L:ℝ) ≤ N := by exact_mod_cast hl
  obtain ⟨hk,hh'⟩ := max_lt_iff.mp hL
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp ht
  have hv := physical_tail hZ J hz.1 hd h₁.le
  have hs := (mem_ball_zero_iff.mp ha).le.trans (min_le_right _ _)
  have hy := shifted_tail p hw m hz.1 hz.2 (by linarith) hd hs
    (by linarith [reserve_pos R D]) h₂.le
  unfold delta
  refine (norm_sub_le _ _).trans_lt ?_
  unfold δ at hv hy
  linarith

end LeanLibrary.OrbitComparison
