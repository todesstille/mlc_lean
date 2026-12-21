module

public import LeanLibrary.ComplexDynamics.MirrorLine.Timing

/-! MirrorLine — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MirrorLine

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.MovingPhase LeanLibrary.TransitTranslation
open LeanLibrary.AnalyticMotion LeanLibrary.PhaseAccuracy LeanLibrary.QuadraticShot

variable {J m : ℕ} {T : ℝ}

open LeanLibrary.CuspMirror LeanLibrary.MeridianArc LeanLibrary.TransitAlignment
open LeanLibrary.OrbitComparison LeanLibrary.HyperbolicComponents
open LeanLibrary.ExteriorLogarithm LeanLibrary.InouShishikura LeanLibrary.Tuning
open scoped ComplexConjugate

variable {L : Ultrafilter ℕ} {U : ℕ → ℂ}
open LeanLibrary.LiftedFamily

/-- In a whole band, at arbitrary large real parts of 1/a,
the first crossing of radius 2 is within O(1) of Re(1/a).
The constants are independent of its fractional part. -/
theorem meridian_gap :
    ∃ δ > 0, ∃ J N : ℕ, ∀ a : ℂ, (N:ℝ) ≤ a⁻¹.re →
    |a⁻¹.im - Real.pi| ≤ δ → param a ∉ mandelbrotSet ∧
    ∃ k : ℕ, 2 < ‖(quadraticMap (param a))^[k] 0‖ ∧
      (∀ j < k, ‖(quadraticMap (param a))^[j] 0‖ ≤ 2) ∧ |(k:ℝ) - a⁻¹.re| ≤ J := by
  obtain ⟨δ,hδ,J,h⟩ := central_strip 1
  obtain ⟨D,hD⟩ := first_possible (1+Real.pi+δ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and hD)
  refine ⟨δ,hδ,J+D+2,N,?_⟩
  intro a ha hb
  let n := ⌊a⁻¹.re⌋₊
  let t := (n:ℂ)-a⁻¹
  have hn : N ≤ n := Nat.le_floor ha
  have h₁ : (n:ℝ) ≤ a⁻¹.re := Nat.floor_le ((Nat.cast_nonneg N).trans ha)
  have h₂ : a⁻¹.re < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hx : |t.re| ≤ 1 := by unfold t;rw [sub_re,natCast_re];exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hy : |t.im+Real.pi| ≤ δ := by
    unfold t
    rw [sub_im,natCast_im,show 0-a⁻¹.im + Real.pi = -(a⁻¹.im-Real.pi) by ring,abs_neg]
    exact hb
  have ht : ‖t‖ ≤ 1+Real.pi+δ := by
    apply le_trans (Complex.norm_le_abs_re_add_abs_im _)
    obtain ⟨h₃,h₄⟩ := abs_le.mp hy
    have hu : |t.im| ≤ Real.pi+δ := abs_le.mpr ⟨by linarith,by linarith [Real.pi_pos]⟩
    linarith
  have he : angle n t = a := by rw [angle,show (n:ℂ)-t = a⁻¹ by unfold t;abel,inv_inv]
  obtain ⟨⟨j,hj,hj'⟩,hl⟩ := And.intro ((hN n hn).1 _ hx hy) ((hN n hn).2 _ ht)
  rw [← he]
  constructor
  · intro hm
    have hu := stays hm n j
    rw [iterate_add_apply,iterate_succ_apply,show quadraticMap (param (angle n t)) 0 =
      param (angle n t) by simp [quadraticMap],← start_shot] at hj'
    exact not_lt.mpr hu hj'
  have hex : ∃ k : ℕ, 2 < ‖(quadraticMap (param (angle n t)))^[k] 0‖ := ⟨_,hj'⟩
  let k := Nat.find hex
  have hk : k ≤ j+(n+1) := Nat.find_min' hex hj'
  have hu : n ≤ k+D := hl _ (Nat.find_spec hex)
  refine ⟨k,Nat.find_spec hex,fun i hi => le_of_not_gt (Nat.find_min hex hi),?_⟩
  rw [he]
  have h₃ : (n:ℝ) ≤ (k:ℝ)+D := by exact_mod_cast hu
  have h₄ : (k:ℝ) ≤ (J:ℝ)+n+1 := by exact_mod_cast (show k ≤ J+n+1 by omega)
  push_cast
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) J],
    by linarith [Nat.cast_nonneg (α := ℝ) D]⟩

end LeanLibrary.MirrorLine
