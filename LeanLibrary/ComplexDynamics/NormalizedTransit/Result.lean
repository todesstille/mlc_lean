module

public import LeanLibrary.ComplexDynamics.NormalizedTransit.Coordinate

/-! Uniform normalization with additive loss of horizontal width. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.NormalizedTransit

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

/-- The auxiliary length is held fixed on parameter disks. Any admissible
choice of that length has the same uniform bounds. -/
theorem uniform_transport (q : Parameters D₀ r₀ R₀ η ρ D R)
    (he : 0 < ε) (he' : ε ≤ allowance) :
    ∃ J L : ℕ, ∃ C > 0, ∃ r > 0, r ≤ r₀ ∧ ∀ {f a N B}, f ∈ baseClass →
      a ∈ ball (0:ℂ) r → a ≠ 0 → |a.im| ≤ a.re → L ≤ N → (N:ℝ)+C ≤ a⁻¹.re →
      1 ≤ B → B ≤ N+1-(J:ℝ) →
      let X := extended f a (initial f a R) N
      let Y := projected f a (initial f a R) N
      Long f a D N X Y ∧ MapsTo Y (wide N) localDisk ∧
        ∃ t, Mark f a Y N J t ∧ ∀ Z, Reference f Z →
          ∃ U, Transport f Z a t Y U N (J+1) B ε ∧ Normalized f a B U := by
  obtain ⟨J,d,hd,hd',hm⟩ := mark_uniform q
  have hp := (budget_bounds he (J+1)).1
  obtain ⟨C,hC,L,r,hr,hc⟩ := long_comparison J D R hp
  obtain ⟨s,hs,hs'⟩ := finite_stability (J+1) allowance_pos
  obtain ⟨b,hb,hb'⟩ := turn_small hp
  have h₀ : 0 < allowance/120 := div_pos allowance_pos (by norm_num)
  refine ⟨J,L+2*J+1,max C (1+reserve R D),hC.trans_le (le_max_left _ _),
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

/-- For every sufficiently small nonzero angle in the closed positive
sector, construct the normalized inverse coordinate on the full closed
band 1 ≤ Re w ≤ Re(1/a) − C. Only the desired accuracy costs width.
The minimum requested width affects the angle threshold alone. -/
theorem normalized_transit (he : 0 < ε) :
    ∃ C > 0, ∀ M : ℝ, ∃ r > 0, ∀ f ∈ baseClass, ∀ a ∈ ball (0:ℂ) r, a ≠ 0 →
      |a.im| ≤ a.re → M ≤ a⁻¹.re-C ∧ ∀ Z, Reference f Z →
        ∃ U, Normalized f a (a⁻¹.re-C) U ∧
          ∀ w ∈ band (a⁻¹.re-C), ‖U w-Z w‖ < ε := by
  obtain ⟨D₀,r₀,R₀,η,D,R,q⟩ := parameters (by norm_num : (0:ℝ) < 1/32) le_rfl
  obtain ⟨J,L,C,hC,r,hr,_,h⟩ := uniform_transport q (lt_min he allowance_pos)
    (min_le_right _ _)
  let A := C+J
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A,ha,?_⟩
  intro M
  obtain ⟨s,hs,_,hT⟩ := q.radius (max (M+A) (L+A+1))
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro f hf a hw hn hp
  obtain ⟨_,_,ht⟩ := hT a (ball_subset_ball (min_le_right _ _) hw) hn hp
  obtain ⟨h0,h1⟩ := max_le_iff.mp ht
  have hb : 1 ≤ a⁻¹.re - A := by linarith [Nat.cast_nonneg (α := ℝ) L]
  let N := ⌊a⁻¹.re-C⌋₊
  have hN : L ≤ N := Nat.le_floor (by unfold A at h1; linarith [Nat.cast_nonneg (α := ℝ) J])
  have hu : (N:ℝ) ≤ a⁻¹.re - C := Nat.floor_le (by
    unfold A at hb;linarith [Nat.cast_nonneg (α := ℝ) J])
  obtain ⟨_,_,_,_,hg⟩ := h hf (ball_subset_ball (min_le_left _ _) hw) hn hp hN
    (by linarith) hb (by unfold A N;linarith [Nat.lt_floor_add_one (a⁻¹.re-C)])
  refine ⟨by linarith,?_⟩
  intro Z hZ
  obtain ⟨U,hd,hU⟩ := hg Z hZ
  exact ⟨U,hU,fun _ hz => (hd.close hz).trans_le (min_le_left _ _)⟩

theorem normalized_exists :
    ∃ C > 0, ∀ M : ℝ, ∃ r > 0, ∀ f ∈ baseClass, ∀ a ∈ ball (0:ℂ) r, a ≠ 0 →
      |a.im| ≤ a.re → M ≤ a⁻¹.re-C ∧ ∃ U, Normalized f a (a⁻¹.re-C) U := by
  obtain ⟨C,hC,h⟩ := normalized_transit allowance_pos
  refine ⟨C,hC,fun M => ?_⟩
  obtain ⟨r,hr,hg⟩ := h M
  refine ⟨r,hr,fun f hf a ha hn hs => ?_⟩
  obtain ⟨Z,hZ⟩ := reference_exists hf
  obtain ⟨hm,hU⟩ := hg f hf a ha hn hs
  obtain ⟨U,hu,_⟩ := hU Z hZ
  exact ⟨hm,U,hu⟩

end LeanLibrary.NormalizedTransit
