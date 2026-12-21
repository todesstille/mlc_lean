module

public import LeanLibrary.ComplexDynamics.SharpSecondCap.Result

/-! Reciprocal phase near the first satellite by the two competing multipliers. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SecondPhaseBand


open Complex Function Set Filter Metric Topology
open LeanLibrary.OuterBridge LeanLibrary.HyperbolicComponents
open LeanLibrary.RotationTree LeanLibrary.ReturnAltitude LeanLibrary.RotationInverse
open LeanLibrary.BlockFraction LeanLibrary.LiftedFamily LeanLibrary.PrimaryCubicUpper
open LeanLibrary.ExternalEscape LeanLibrary.GreenContinuity LeanLibrary.ParameterHeight
open LeanLibrary.ParameterRays LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate
variable {q m n : ℕ} {u w v z e : ℂ} {B T : ℝ}

/-- The upper half-plane for the first coordinate and the deep side
of its reciprocal both give actual interior or closed parameters. -/
theorem exterior_band :
    ∃ B > (0:ℝ), ∃ ρ > (0:ℝ), ∀ᶠ q : ℕ in atTop, ∀ u : ℂ, ‖u‖ < ρ →
      plane q u ∉ mandelbrotSet → 0 < u⁻¹.im ∧ u⁻¹.im ≤ B := by
  obtain ⟨C,_,h⟩ := setup
  obtain ⟨l,hl⟩ := h.exists
  obtain ⟨r,K,b⟩ := hl 1
  have hr := b.regime.1.pos
  refine ⟨lossR r,loss_pos hr,targetR r,target_pos hr,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop K)] with q hq
  have hh : LargeList K [(q:ℤ)] := by
    intro m hm
    simp only [List.mem_singleton] at hm
    subst m
    simpa using hq
  obtain ⟨F,Ω,d⟩ := (base_chart r).append b hh
  intro u hu hw
  have hi : u.im < 0 := by
    by_contra! h
    exact hw (closure_minimal mainCardioid_subset_mandelbrotSet isClosed_mandelbrotSet
      (BottomCut.upper_cardioid h))
  have hn : u ≠ 0 := by rintro rfl; simp at hi
  refine ⟨by rw [inv_im];exact div_pos (neg_pos.mpr hi) (normSq_pos.mpr hn),?_⟩
  by_contra! h
  have he := inward d (mem_ball_zero_iff.mpr hu) ((deep_iff hn).mpr h)
  apply hw
  simpa only [plane,CriticalShot.angle,comp_apply,id_eq,fractions,DigitChart.fraction,
    Int.cast_natCast] using interior_subset he

end LeanLibrary.SecondPhaseBand
