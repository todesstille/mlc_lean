module

public import LeanLibrary.ComplexDynamics.ChildSlope.Result

/-! Uniform normalization with additive loss of horizontal width. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.UniformChildSlope
open LeanLibrary.NormalizedTransit

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.RegularOrbit LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {f h Y X W Z U V : ℂ → ℂ} {z w a b t x y u v : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

variable {D₀ r₀ R₀ η C : ℝ}

/-- The order of choices matters. In particular J precedes the accuracy
used to cover any compact transition region at the critical edge. -/
theorem fixed_mark (q : Parameters D₀ r₀ R₀ η ρ D R)
    : ∃ J : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ allowance →
    ∃ L : ℕ, ∃ C > 0, ∃ r > 0, r ≤ r₀ ∧ ∀ {f a N B}, f ∈ baseClass →
      a ∈ ball (0:ℂ) r → a ≠ 0 → |a.im| ≤ a.re → L ≤ N → (N:ℝ)+C ≤ a⁻¹.re →
      1 ≤ B → B ≤ N+1-(J:ℝ) →
      let X := extended f a (initial f a R) N
      let Y := projected f a (initial f a R) N
      Long f a D N X Y ∧ MapsTo Y (wide N) localDisk ∧
        ∃ t, Mark f a Y N J t ∧ ∀ Z, Reference f Z →
          ∃ U, Transport f Z a t Y U N (J+1) B ε ∧ Normalized f a B U := by
  obtain ⟨J,d,hd,hd',hm⟩ := mark_uniform q
  refine ⟨J,?_⟩
  intro ε he he'
  have hp := (budget_bounds he (J+1)).1
  obtain ⟨C,hC,L,r,hr,hc⟩ := long_comparison J D R hp
  obtain ⟨s,hs,hs'⟩ := finite_stability (J+1) allowance_pos
  obtain ⟨b,hb,hb'⟩ := turn_small hp
  have h₀ : 0 < allowance/120 := div_pos allowance_pos (by norm_num)
  refine ⟨L+2*J+1,max C (1+reserve R D),hC.trans_le (le_max_left _ _),
    min d (min r (min s (min b (allowance/120)))),by positivity,
    (min_le_left _ _).trans hd',?_⟩
  intro f a N B hf ha hn hw hN ht hB hB'
  obtain ⟨h1,h2,h3,h4,h5⟩ := (show dist a 0 < d ∧ dist a 0 < r ∧ dist a 0 < s ∧
    dist a 0 < b ∧ dist a 0 < allowance/120 by simpa only [mem_ball,lt_min_iff] using ha)
  obtain ⟨_,p,hY⟩ := hm f hf a (mem_ball.mpr h1) hn hw
  obtain ⟨l,hY',t,m⟩ := hY N (by omega) (by linarith [le_max_right C (1+reserve R D)])
  refine ⟨l,hY',t,m,?_⟩
  intro Z hZ
  have hu := hc hf (mem_ball.mpr h2) (show L ≤ N by omega)
    (by linarith [le_max_left C (1+reserve R D)]) p l m hZ.toParametrization hY'
  obtain ⟨U,hU⟩ := transport_exists hZ l m p.control.input he he' hB'
    (hb' a (mem_ball.mpr h4)) (fun w h => hu _ ⟨h.1,h.2.trans hB'⟩)
  refine ⟨U,hU,normalize_transport hU l m p.control.input (by omega) hB
    (hs' f hf a (mem_ball.mpr h3)) ?_⟩
  rw [dist_zero_right] at h5
  linarith [p.control.input.upper]

end LeanLibrary.UniformChildSlope
