module

public import LeanLibrary.ComplexDynamics.AbelSampling.Result
public import LeanLibrary.ComplexDynamics.MarkedStrip.Result
public import LeanLibrary.ComplexDynamics.CriticalTransit.Result

/-! The two orbit samples after matching the marked iterate. -/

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

/-- Only the marked value, its horizontal position, and the Abel equation
are needed for the compact part of the argument. -/
theorem inside (m : Mark f a Y N J t) (h : 0 ≤ z.re)
    (hu : (J:ℝ) + z.re ≤ N + 1) : t + z ∈ wide N := by
  obtain ⟨hl,hh⟩ := m.inside
  unfold wide
  simp only [mem_ofPred_eq,add_re]
  constructor <;> linarith [m.left]

theorem long_sample (l : Long f a D N X Y) (m : Mark f a Y N J t)
    (hn : J+n ≤ N) : Y (t + n) = orbit f a (J+n) := by
  induction n with
  | zero => simpa using m.value
  | succ n ih =>
    have hx : (J:ℝ) + n + 1 ≤ N := by exact_mod_cast hn
    have hu : t + n ∈ wide N :=
      inside m (by simp) (by rw [natCast_re]; linarith)
    have hv : t + n + 1 ∈ wide N := by
      rw [add_assoc]
      exact inside m (by simp;positivity) (by simp;linarith)
    rw [Nat.cast_succ,← add_assoc,← (l.abel _ hu _ hv).mpr rfl,ih (by omega),
      ← Nat.add_assoc,orbit_step]
    rfl

theorem old_sample (h : Parametrization f Z) (n : ℕ) :
    Z (1 + n) = post f n := by
  induction n with
  | zero => simpa [post] using h.marked
  | succ n ih =>
    have hm : 1 + (n:ℂ) ∈ target := by
      change 1 ≤ (1 + (n:ℂ)).re
      simp
    rw [Nat.cast_succ,← add_assoc,← h.add _ hm,ih,critical_step]

def delta (Y Z : ℂ → ℂ) (t : ℂ) (J : ℕ) (z : ℂ) :=
  Y (t + z) - Z (1 + J + z)

theorem sample_eq (l : Long f a D N X Y) (m : Mark f a Y N J t)
    (h : Parametrization f Z) (hn : J + n ≤ N) :
    delta Y Z t J n = orbit f a (J+n) - post f (J+n) := by
  rw [delta,long_sample l m hn,← old_sample h,Nat.cast_add,add_assoc]

theorem shifted_right (J : ℕ) (hz : z ∈ right) : 1 + J + z ∈ target := by
  change 0 < z.re at hz
  change 1 ≤ (1 + (J:ℂ) + z).re
  simp only [add_re,one_re,natCast_re]
  linarith [Nat.cast_nonneg (α := ℝ) J]

theorem slab_wide (m : Mark f a Y N J t) (hn : J + M ≤ N) (hz : z ∈ slab M) :
    t + z ∈ wide N := by
  have hh : (J:ℝ) + M ≤ N := by exact_mod_cast hn
  exact inside m hz.1.le (by linarith [hz.2])

theorem delta_data (l : Long f a D N X Y) (m : Mark f a Y N J t)
    (h : Parametrization f Z) (hb : MapsTo Y (wide N) localDisk) (hn : J + M ≤ N) :
    AnalyticOnNhd ℂ (delta Y Z t J) (slab M) ∧ ∀ z ∈ slab M, ‖delta Y Z t J z‖ ≤ 1 := by
  constructor
  · intro z hz
    exact ((l.analytic _ (slab_wide m hn hz)).comp
      (analyticAt_const.fun_add analyticAt_id)).fun_sub
      ((h.analytic _ (shifted_right J hz.1)).comp (analyticAt_const.fun_add analyticAt_id))
  · intro z hz
    have hu := mem_ball_zero_iff.mp (hb (slab_wide m hn hz))
    unfold radius at hu
    exact (norm_sub_le _ _).trans (by linarith [(h.small _ (shifted_right J hz.1)).2])

theorem compact_comparison (J : ℕ) {K : Set ℂ} (hk : IsCompact K) (hi : K ⊆ right)
    (he : 0 < ε) : ∃ L : ℕ, ∃ r > 0, ∀ {f a D N X Y Z t}, f ∈ baseClass → a ∈ ball (0:ℂ) r →
      L ≤ N → Long f a D N X Y → Mark f a Y N J t → Parametrization f Z →
      MapsTo Y (wide N) localDisk → ∀ z ∈ K, ‖delta Y Z t J z‖ < ε := by
  obtain ⟨M,ht⟩ := finite_test hk hi 1 he
  obtain ⟨r,hr,hf⟩ := finite_stability (J+(M+2)) (by positivity : 0 < 1 / ((M:ℝ)+1))
  refine ⟨J+(M+2),r,hr,?_⟩
  intro f a D N X Y Z t h hb hN l m hZ hd
  obtain ⟨ha,hb'⟩ := delta_data l m hZ hd hN
  apply ht _ ha hb'
  intro k hk'
  have hu : J+(k+2) ≤ J+(M+2) := by omega
  rw [show (k:ℂ)+2 = ↑(k+2:ℕ) by push_cast;rfl,sample_eq l m hZ (hu.trans hN)]
  exact (hf f h a hb _ hu).le

end LeanLibrary.OrbitComparison
