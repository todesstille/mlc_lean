module

public import LeanLibrary.ComplexDynamics.SecondPhaseBand.Chord

/-! SecondPhaseBand — Result. -/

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

/-- Simultaneous control of the inverse chart, for every exterior
point in the indicated ball and both possible signs. -/
theorem chart :
    ∃ B > (0:ℝ), ∃ N : ℕ, ∀ q ≥ N, ∀ m ≥ N, ∀ e : ℂ, (e = 1 ∨ e = -1) →
    ∀ w ∉ mandelbrotSet,
    let T := (q:ℝ)^3 * (m:ℝ)^2 * dist w (plane q (e/m))
    T ≤ (m:ℝ) →
    ∃ z : ℂ, w = plane q (e/((m:ℂ)-z)) ∧
      0 < -(e.re*z.im) ∧ -(e.re*z.im) ≤ B ∧ T ≤ 84 * ‖z‖ ∧ ‖z‖ ≤ T := by
  obtain ⟨B,hB,ρ,hρ,h⟩ := exterior_band
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (disc.and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (max 1 (2/ρ))))))
  refine ⟨B,hB,N,?_⟩
  intro q hq m hm e he w hw T ht
  have hm₁ : (1:ℝ) < m := (le_max_left _ _).trans_lt (hN m hm).2.2
  have hm₀ := zero_lt_one.trans hm₁
  have he' : ‖e‖ = 1 := by rcases he with rfl|rfl <;> simp
  have h₀ : ‖e/(m:ℂ)‖ ≤ 1 := by
    rw [norm_div,he',Complex.norm_natCast,div_le_one hm₀]
    exact hm₁.le
  have h₁ : (q:ℝ)^3 * dist w (plane q (e/m)) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm₀)
    unfold T at ht
    nlinarith
  obtain ⟨u,hu,hl,hr⟩ := (hN q hq).2.1 _ _ h₀ h₁
  have h₂ : 3 * ((m:ℝ)^2 * dist u (e/m)) ≤ T := by
    unfold T
    linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (m:ℝ))]
  have h₃ : T ≤ 42 * ((m:ℝ)^2 * dist u (e/m)) := by
    unfold T
    linarith [mul_le_mul_of_nonneg_left hr (sq_nonneg (m:ℝ))]
  obtain ⟨hn,hb,ha,hc⟩ := phase hm₁.le ht he' h₂ h₃
  have h₄ : ‖u‖ < ρ :=
    hb.trans_lt ((div_lt_comm₀ hm₀ hρ).mpr ((le_max_right _ _).trans_lt (hN m hm).2.2))
  have hi := (hN q hq).1 _ h₄ (hu ▸ hw)
  have he₀ := norm_ne_zero_iff.mp (he'.trans_ne one_ne_zero)
  refine ⟨(m:ℂ)-e/u,?_,?_,?_,ha,hc⟩
  · rw [sub_sub_cancel,div_div_cancel₀ he₀,hu]
  · rcases he with rfl|rfl <;> simpa [div_eq_mul_inv] using hi.1
  rcases he with rfl|rfl <;> simpa [div_eq_mul_inv] using hi.2

end LeanLibrary.SecondPhaseBand
