module

public import LeanLibrary.ComplexDynamics.PeriodicEdges.Cone

/-! PeriodicEdges — Right. -/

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

theorem left_and_right (C : ℝ) :
    ∃ B > (0:ℝ), ∀ᶠ q : ℕ in atTop, ∀ t : ℝ, 0 < t → t ≤ height q →
      ∀ y : ℝ, |y-1/2^q| ≤ C*t ∨ |y-2/2^q| ≤ C*t →
        (q:ℝ)^3 * dist (parameterRay (direction y) t) (plane q 0) ≤ B := by
  obtain ⟨b,hb,hh⟩ := at_dyadic C
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  refine ⟨8*b+42,by positivity,?_⟩
  filter_upwards [hh,scale 1,eventually_ge_atTop (N+2)] with q hq hs hn
  intro t ht ht' y hy
  rcases hy with he|he
  · exact (hq t ht ht' y he).trans (by linarith)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  have he' : |y-1/2^n| ≤ C*t := by
    rwa [show (1:ℝ)/2^n = 2/2^n.succ by rw [pow_succ];field_simp]
  have hu : t ≤ height n :=
    ht'.trans (by rw [height,height,pow_succ,← div_div]; exact half_le_self (height_pos n).le)
  have hv := hN n (by omega) t ht hu y he'
  have ha : plane n 0 = plane n.succ 1 := by simp [plane,angle]
  have hw : (n.succ:ℝ)^3 ≤ 8*(n:ℝ)^3 := by
    have hu : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    rw [Nat.cast_succ]
    exact (pow_le_pow_left₀ (by positivity) (show (n:ℝ)+1 ≤ 2*n by linarith)
      3).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (dist_triangle _ (plane n 0) _) (by positivity)).trans ?_
  rw [mul_add]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_right hw dist_nonneg).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv (by norm_num))
  rw [ha]
  simpa using (hs 1 0 (by simp) (by simp)).2

theorem error (hq : 1 ≤ q) :
    0 ≤ firstAngle q - 1/2^q ∧ firstAngle q - 1/2^q ≤ 2/4^q := by
  have hp : (2:ℝ) ≤ 2^q := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hq
  have hd : (0:ℝ) < 2^q - 1 := by linarith
  have he : firstAngle q - 1/2^q = 1/((2^q-1)*2^q) := by
    unfold firstAngle
    field_simp
    ring
  rw [he,show (4:ℝ)^q = (2^q)^2 by rw [← pow_mul,mul_comm,pow_mul];norm_num]
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end LeanLibrary.PeriodicEdges
