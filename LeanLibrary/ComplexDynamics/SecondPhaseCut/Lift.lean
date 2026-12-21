module

public import LeanLibrary.ComplexDynamics.SecondPhaseBand.Result

/-! Slice the two lifted parameter rays at prescribed real phases. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SecondPhaseCut


open Complex Function Set Filter Metric Topology
open LeanLibrary.OuterBridge LeanLibrary.HyperbolicComponents
open LeanLibrary.RotationTree LeanLibrary.ReturnAltitude LeanLibrary.RotationInverse
open LeanLibrary.BlockFraction LeanLibrary.LiftedFamily LeanLibrary.PrimaryCubicUpper
open LeanLibrary.ExternalEscape LeanLibrary.GreenContinuity LeanLibrary.ParameterHeight
open LeanLibrary.ParameterRays LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate
variable {q m n : ℕ} {u w v z e : ℂ} {B T : ℝ}

open LeanLibrary.SecondPhaseBand

/-- The inverse phase is continuous on the whole part of a ray on
which the chord bound is known. -/
theorem lift_continuous (hq : 0 < q) (hm : 2 ≤ (m:ℝ)) (he : ‖e‖ = 1)
    (h : ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      3 * dist a b ≤ (q:ℝ)^3 * dist (plane q a) (plane q b))
    {S : Set ℝ} {a f : ℝ → ℂ} (ha : ContinuousOn a S)
    (hf : ∀ t ∈ S, a t = plane q (e/((m:ℂ)-f t)) ∧ ‖f t‖ ≤ (m:ℝ)/2) :
    ContinuousOn f S := by
  let g (t : ℝ) := e/((m:ℂ)-f t)
  have he' : e ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have hg (t : ℝ) (ht : t ∈ S) : ‖g t‖ ≤ 1 ∧ g t ≠ 0 := by
    have hh := norm_sub_norm_le (m:ℂ) (f t)
    rw [Complex.norm_natCast] at hh
    have hd : 1 ≤ ‖(m:ℂ)-f t‖ := by linarith [(hf t ht).2]
    have hn := norm_pos_iff.mp (zero_lt_one.trans_le hd)
    exact ⟨by unfold g
              rw [norm_div,he,div_le_one (zero_lt_one.trans_le hd)]
              exact hd,div_ne_zero he' hn⟩
  have hc : ContinuousOn g S := by
    apply Metric.continuousOn_iff.mpr
    intro x hx ε hε
    have hh : 0 < (q:ℝ)^3 := by positivity
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousOn_iff.mp ha x hx (ε/(q:ℝ)^3) (by positivity)
    refine ⟨δ,hδ,?_⟩
    intro y hy hy'
    have hh' := (lt_div_iff₀' hh).mp (hd y hy hy')
    rw [(hf y hy).1,(hf x hx).1] at hh'
    have hd' := h _ _ (hg y hy).1 (hg x hx).1
    exact lt_of_le_of_lt (by linarith [dist_nonneg (x := g y) (y := g x)] :
      dist (g y) (g x) ≤ 3 * dist (g y) (g x)) (hd'.trans_lt hh')
  apply (continuousOn_const (c := (m:ℂ)) |>.sub
    ((continuousOn_const (c := e)).div hc fun t ht => (hg t ht).2)).congr
  intro t _
  change f t = (m:ℂ) - e/(e/((m:ℂ)-f t))
  rw [div_div_cancel₀ he',sub_sub_cancel]

end LeanLibrary.SecondPhaseCut
