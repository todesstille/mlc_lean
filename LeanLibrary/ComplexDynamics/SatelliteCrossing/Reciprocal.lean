module

public import LeanLibrary.ComplexDynamics.SatelliteCrossing.Crossing
public import LeanLibrary.ComplexDynamics.StripCuts.Result

/-! SatelliteCrossing — Reciprocal. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteCrossing

open Complex Function Set Filter Metric Topology
open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.BlockFraction
open LeanLibrary.HighTypeLimb LeanLibrary.RotationSheets LeanLibrary.RotationTree
open LeanLibrary.LiftedFamily LeanLibrary.DigitChart LeanLibrary.SatelliteTower
open LeanLibrary.HyperbolicComponents LeanLibrary.RationalSatelliteChains
open LeanLibrary.SatelliteNesting LeanLibrary.PhysicalDiskTower
open LeanLibrary.FixedCopyStart LeanLibrary.PrimaryCascade LeanLibrary.LimbParameterTransfer
variable {ang : ℕ → ℚ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ}
variable {n d : ℕ} {m : ℤ} {θ : ℚ} {R C K r B : ℝ} {a b z : ℂ}
variable {P F : ℂ → ℂ} {γ : ℝ → ℂ} {S : Set ℂ}
open LeanLibrary.FiniteLimbScale LeanLibrary.LimbSheets LeanLibrary.ClosedWake
open LeanLibrary.TowerBarrier LeanLibrary.MarkedWake LeanLibrary.BottomCut

/-- The parameter-plane input in the coordinates of Proposition 4.19.
The integer m may have either sign. Increasing t lists the two real
ends in increasing order. The order can always be reversed. -/
structure Arc (F : ℂ → ℂ) (m : ℤ) (C : ℝ) (γ : ℝ → ℂ) : Prop where
  continuous : ContinuousOn γ (Icc (-1) 1)
  left : γ (-1) = ((m:ℂ)+1)⁻¹
  right : γ 1 = ((m:ℂ)-1)⁻¹
  below : ∀ t ∈ Ioo (-1) 1, (γ t).im < 0
  bounded : ∀ t ∈ Ioo (-1) 1, ‖(m:ℂ)-(γ t)⁻¹‖ ≤ C
  exterior : ∀ t ∈ Ioo (-1) 1, F (γ t) ∉ baseSet

theorem Arc.cross (h : Arc F m C γ) (hm : 2 ≤ |(m:ℝ)|) :
    Crossing (F ∘ fraction m) C := by
  have ha : (m:ℂ)+1 ≠ 0 := by
    intro he
    have hu := congrArg Complex.re he
    simp only [add_re,intCast_re,one_re,zero_re] at hu
    rw [show (m:ℝ) = -1 by linarith] at hm
    norm_num at hm
  have hb : (m:ℂ)-1 ≠ 0 := by
    intro he
    have hu := congrArg Complex.re he
    simp only [sub_re,intCast_re,one_re,zero_re] at hu
    rw [show (m:ℝ) = 1 by linarith] at hm
    norm_num at hm
  have hz : ∀ t ∈ Icc (-1:ℝ) 1, γ t ≠ 0 := by
    rintro t ⟨hl,hr⟩
    rcases hl.eq_or_lt with rfl|hl
    · rw [h.left]
      exact inv_ne_zero ha
    rcases hr.eq_or_lt with rfl|hr
    · rw [h.right]
      exact inv_ne_zero hb
    intro he
    simpa [he] using h.below t ⟨hl,hr⟩
  apply crossing_of_path (γ := fun t => (m:ℂ) - (γ t)⁻¹)
    (continuousOn_const.sub (h.continuous.inv₀ hz))
  · simp [h.left]
  · simp [h.right]
  · exact h.bounded
  intro t ht
  constructor
  · rw [sub_im,intCast_im,inv_im]
    exact sub_neg.mpr (div_pos (neg_pos.mpr (h.below t ht))
      (normSq_pos.mpr (hz t (Ioo_subset_Icc_self ht))))
  simpa only [comp_apply,fraction,sub_sub_cancel,inv_inv] using h.exterior t ht

theorem Arc.block {L : List ℤ} (h : Arc (P ∘ fractions L) m C γ)
    (hm : 2 ≤ |(m:ℝ)|) : Crossing (P ∘ window L m) C :=
  h.cross hm

end LeanLibrary.SatelliteCrossing
