module

public import LeanLibrary.ComplexDynamics.RayPhaseWindow.Normalized
public import LeanLibrary.ComplexDynamics.PrimaryRotationSize.Result

/-! RayPhaseWindow — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayPhaseWindow

open Function Set Filter Metric Topology Complex
open LeanLibrary.FlightClock LeanLibrary.OuterBridge LeanLibrary.ParameterRays
open LeanLibrary.DynamicalRays LeanLibrary.UnitFractionOrbit LeanLibrary.MeridianArc
variable {n l m q N k J : ℕ} {a D A h H t : ℝ} {w e s : ℂ}

theorem scale (he : e = 1 ∨ e = -1) (ha : 1 < a) (hm : 2*a < m)
    (hs : ‖s‖ < a) :
    ‖e / ((m:ℂ)-s)‖ ≤ 1 ∧ ‖e/(m:ℂ)‖ ≤ 1 ∧
    dist (e / ((m:ℂ)-s)) (e/(m:ℂ)) ≤ 2*a/(m:ℝ)^2 := by
  have hn : ‖e‖ = 1 := by rcases he with rfl|rfl <;> simp
  have hp := norm_sub_norm_le (m:ℂ) s
  rw [Complex.norm_natCast] at hp
  have hg : 1 < ‖(m:ℂ)-s‖ := by linarith
  refine ⟨?_,?_,?_⟩
  · rw [norm_div,hn]
    exact (div_le_one (by linarith)).mpr hg.le
  · rw [norm_div,hn,Complex.norm_natCast]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hh := PrimaryRotationSize.angle_radius hm (by linarith) hs
  rw [div_eq_mul_inv,div_eq_mul_inv e,dist_eq_norm,← mul_sub,norm_mul,hn,one_mul]
  simpa only [CriticalShot.angle,sub_zero,dist_eq_norm] using hh

/-- Uniform parameter-space scale of a full height window, including
an arbitrarily growing number of periods on either side. -/
theorem localization :
    ∃ B > (1:ℝ), ∀ᶠ q : ℕ in atTop,
    ∀ b ∈ ({firstAngle q,2*firstAngle q} : Set ℝ), ∃ e : ℂ, (e = 1 ∨ e = -1) ∧
    ∀ l m : ℕ, 2*(B+l) < m → ∀ t ∈ Window q m l,
      (q:ℝ)^3 * (m:ℝ)^2 * dist (parameterRay (direction b) t) (plane q (e/m)) ≤
        84*(B+l) := by
  obtain ⟨J,B,hB,h⟩ := uniform
  refine ⟨B+J+2,by linarith [Nat.cast_nonneg (α := ℝ) J],?_⟩
  filter_upwards [h,MeridianArc.scale 1] with q hq hq' b hb
  obtain ⟨e,he,hu⟩ := hq b hb
  refine ⟨e,he,?_⟩
  intro l m hm t ht
  have hm' : (J:ℝ)+l ≤ m := by linarith
  obtain ⟨s,hs,hp⟩ := hu l m (by exact_mod_cast hm') t ht
  have ha : 1 < B+J+2+l := by linarith
  obtain ⟨hs₁,hs₂,hd⟩ := scale he ha hm (lt_of_le_of_lt hs (by linarith))
  rw [hp]
  have hv := (hq' _ _ hs₁ hs₂).2.trans (mul_le_mul_of_nonneg_left hd (by norm_num))
  have hm'' : (0:ℝ) < m := by linarith
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hv
  linarith

end LeanLibrary.RayPhaseWindow
