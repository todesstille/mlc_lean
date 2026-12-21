module

public import LeanLibrary.ComplexDynamics.MarkedCut.Relative

/-! Normalized coordinates suitable for the critical inverse. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedCut

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.NormalizedTransit
open LeanLibrary.CriticalInverse LeanLibrary.ExteriorStep
open LeanLibrary.RegularOrbit LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {f g j h Y X W Z U V : ℂ → ℂ} {z w a b t x y u v : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

/-- The extra cut condition covers a whole closed fundamental band
except at its unique critical-value mark. -/
structure Clear (f : ℂ → ℂ) (a : ℂ) (B : ℝ) (U : ℂ → ℂ) : Prop
    extends Normalized f a B U where
  room : 3 ≤ B
  slit : ∀ w ∈ band B, w.re ≤ 2 → w ≠ 1 → U w ∈ CriticalInverse.window
  second : fixedPt f a ∈ CriticalInverse.window

theorem clear_of_comparison (hf : f ∈ baseClass) (hg : Tilted f g) (hj : Inverse g j)
    (hB : 3 ≤ B) (hU : Normalized f a B U) (ha : ‖turn a-1‖ < allowance)
    (hs : fixedPt f a ∈ CriticalInverse.window)
    (hc : ∀ z ∈ band B, ‖U z-physical j z‖ < allowance) :
    Clear f a B U := ⟨hU,hB,fun _ => slit_band hf hg hj hB hU ha hc,hs⟩

theorem clear_bands :
    ∃ C > 0, ∀ M : ℝ, ∃ r > 0, ∀ f ∈ baseClass, ∀ a ∈ ball (0:ℂ) r, a ≠ 0 →
      |a.im| ≤ a.re → M ≤ a⁻¹.re-C ∧ ∃ U, Clear f a (a⁻¹.re-C) U := by
  obtain ⟨C,hC,h⟩ := normalized_transit allowance_pos
  obtain ⟨s,hs,hs'⟩ := turn_small allowance_pos
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp
    (CriticalInverse.window_open.mem_nhds zero_window)
  obtain ⟨D₀,r₀,R₀,η,D,R,q⟩ := parameters (by norm_num : (0:ℝ) < 1/32) le_rfl
  obtain ⟨b,hb,_,hT⟩ := q.uniform 1
  refine ⟨C,hC,fun M => ?_⟩
  obtain ⟨r,hr,hg⟩ := h (max M 3)
  refine ⟨min r (min s (min b (d/60))),by positivity,?_⟩
  intro f hf a ha hn hw
  obtain ⟨h1,h2,h3,h4⟩ := (show dist a 0 < r ∧ dist a 0 < s ∧ dist a 0 < b ∧
    dist a 0 < d/60 by simpa only [mem_ball,lt_min_iff] using ha)
  obtain ⟨hm,hU⟩ := hg f hf a (mem_ball.mpr h1) hn hw
  obtain ⟨hg',hB⟩ := max_le_iff.mp hm
  obtain ⟨g,j,hg,hj,_,hz⟩ := parabolic_strip hf
  obtain ⟨U,hu,hc⟩ := hU _ ⟨hz,fun _ => physical_safe hf hg hj⟩
  obtain ⟨_,p,_⟩ := hT f hf a (mem_ball.mpr h3) hn hw
  refine ⟨hg',U,clear_of_comparison hf hg hj hB hu (hs' _ (mem_ball.mpr h2)) (hd' ?_) hc⟩
  rw [dist_zero_right] at h4
  exact mem_ball_zero_iff.mpr (by linarith [p.control.input.upper])

end LeanLibrary.MarkedCut
