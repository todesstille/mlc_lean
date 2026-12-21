module

public import LeanLibrary.ComplexDynamics.PeriodicEdges.Right

/-! PeriodicEdges — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodicEdges

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays
open LeanLibrary.MandelbrotUniformization LeanLibrary.CriticalCoordinate
open LeanLibrary.HyperbolicComponents
open LeanLibrary.DiskRadical LeanLibrary.InnerMultiplier
open LeanLibrary.DyadicOrientation LeanLibrary.ExteriorCone LeanLibrary.RayWindow
open LeanLibrary.UnitFractionOrbit LeanLibrary.LeftRay LeanLibrary.MeridianArc
open LeanLibrary.CriticalShot LeanLibrary.CompanionTip
open LeanLibrary.OuterBridge LeanLibrary.QuadraticShot
variable {n q : ℕ} {a s t δ x y B C : ℝ} {c : ℂ}

/-- Both edges are controlled to within C times the current potential,
with fixed positive lower cutoff ε at the second dyadic scale. -/
theorem edges {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∃ B > (0:ℝ), ∀ᶠ q : ℕ in atTop, ∀ t : ℝ, ε/4^q ≤ t → t ≤ height q →
      ∀ y : ℝ, |y-firstAngle q| ≤ C*t ∨ |y-2*firstAngle q| ≤ C*t →
        (q:ℝ)^3 * dist (parameterRay (direction y) t) (plane q 0) ≤ B := by
  obtain ⟨B,hB,hh⟩ := left_and_right (C+4/ε)
  refine ⟨B,hB,?_⟩
  filter_upwards [hh,eventually_ge_atTop 1] with q hq h₁
  intro t ht hu y hy
  have hp := lt_of_lt_of_le (by positivity) ht
  have hb : 4/4^q ≤ 4/ε*t :=
    (show (4:ℝ)/4^q = 4/ε*(ε/4^q) by field_simp).le.trans
      (mul_le_mul_of_nonneg_left ht (by positivity))
  obtain ⟨h₀,h₂⟩ := error h₁
  apply hq t hp hu y
  rw [add_mul]
  rcases hy with he|he
  · left
    apply (abs_sub_le y (firstAngle q) (1/2^q)).trans
    rw [abs_of_nonneg h₀]
    exact add_le_add he ((h₂.trans (by gcongr;norm_num : 2/(4:ℝ)^q ≤ 4/4^q)).trans hb)
  right
  apply (abs_sub_le y (2*firstAngle q) (2/2^q)).trans
  apply add_le_add he
  rw [show 2*firstAngle q - 2/2^q = 2*(firstAngle q-1/2^q) by ring,
    abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)).trans
    (by rw [← mul_div_assoc];norm_num;exact hb)

theorem cross_section {ε : ℝ} (hε : 0 < ε) :
    ∃ B > (0:ℝ), ∀ᶠ q : ℕ in atTop, ∀ t : ℝ, ε/2^q ≤ t → t ≤ height q →
      ∀ y ∈ Icc (firstAngle q) (2*firstAngle q),
        (q:ℝ)^3 * dist (parameterRay (direction y) t) (plane q 0) ≤ B := by
  obtain ⟨B,hB,hh⟩ := edges hε (2/ε)
  refine ⟨B,hB,?_⟩
  filter_upwards [hh,eventually_ge_atTop 1] with q hq h₁
  intro t ht hu y hy
  have hm : (2:ℝ) ≤ 2^q := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h₁
  have hs : ε/4^q ≤ ε/2^q := by gcongr;norm_num
  apply hq t (hs.trans ht) hu y
  left
  rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
  refine (show y-firstAngle q ≤ firstAngle q by linarith [hy.2]).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 2/ε by positivity))
  rw [show (2:ℝ)/ε*(ε/2^q) = 2/2^q by field_simp,firstAngle,
    div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

end LeanLibrary.PeriodicEdges
