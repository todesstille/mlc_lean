module

public import LeanLibrary.ComplexDynamics.PeriodicEdges.Anchors

/-! PeriodicEdges — Cone. -/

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

theorem radius_factor (hd : |y-x| ≤ C*t) :
    t^2 + (2*Real.pi*(y-x))^2 ≤ (1+(2*Real.pi*C)^2)*t^2 := by
  have he : |2*Real.pi*(y-x)| ≤ 2*Real.pi*C*t := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi),mul_assoc (2*Real.pi) C t]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs, mul_pow (2*Real.pi*C) t] at hh
  linarith

theorem at_dyadic (C : ℝ) :
    ∃ B > (0:ℝ), ∀ᶠ q : ℕ in atTop, ∀ t : ℝ, 0 < t → t ≤ height q →
      ∀ y : ℝ, |y-1/2^q| ≤ C*t →
        (q:ℝ)^3 * dist (parameterRay (direction y) t) (plane q 0) ≤ B := by
  obtain ⟨b,hb,hh⟩ := anchors
  let a := 1 + (2*Real.pi*C)^2
  have ha : 1 ≤ a := le_add_of_nonneg_right (sq_nonneg _)
  have hp : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hl : ∀ᶠ n : ℕ in atTop, a * height n ≤ 1 :=
    (show Tendsto (fun n => a * height n) atTop (nhds 0) by
      simpa using approach.const_mul a).eventually (ge_mem_nhds one_pos)
  refine ⟨8*(ExteriorCone.factor a ^ 2 * (84*b) + 42*(b+1)),by positivity,?_⟩
  suffices he : ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 < t → t ≤ height (n+1) →
      ∀ y : ℝ, |y-1/2^(n+1)| ≤ C*t →
        ((n+1:ℕ):ℝ)^3 * dist (parameterRay (direction y) t) (plane (n+1) 0) ≤
          8*(ExteriorCone.factor a ^ 2 * (84*b) + 42*(b+1)) by
    obtain ⟨N,hN⟩ := eventually_atTop.mp he
    apply eventually_atTop.mpr
    refine ⟨N+1,fun j hj => ?_⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact hN j (by omega)
  filter_upwards [hh,scale (b+1),hl,eventually_ge_atTop 1] with n hn hs h₁ h₂
  obtain ⟨z,hz,hm,hu⟩ := hn
  intro t ht ht' y hy
  have he : height (n+1) = height n/2 := by rw [height,height,pow_succ,div_div]
  have ht'' : t ≤ height n := by linarith
  have hd : dist z (-1:ℂ) ≤ b+1 := by
    simpa [dist_eq_norm] using (norm_sub_le z (-1:ℂ)).trans
      (add_le_add_left hz ‖(-1:ℂ)‖)
  have hs' := (hs z (-1) (by linarith) (by simpa using hb.le)).2
  have hr : plane (n+1) 0 = plane n (-1) := by simp [plane,angle]
  have hw : ((n:ℝ)+1)^3 ≤ 8*(n:ℝ)^3 := by
    have hu : 1 ≤ (n:ℝ) := by exact_mod_cast h₂
    exact (pow_le_pow_left₀ (by positivity) (show (n:ℝ)+1 ≤ 2*n by linarith)
      3).trans_eq (by ring)
  have hc' := propagate ha ht ((mul_le_mul_of_nonneg_left ht'' hp.le).trans h₁) hm
    (radius_factor hy)
  rw [hr,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul hw (dist_triangle _ (plane n z) _) (dist_nonneg) (by positivity)).trans ?_
  rw [mul_assoc,mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add _ (hs'.trans (mul_le_mul_of_nonneg_left hd (by norm_num)))
  exact (mul_le_mul_of_nonneg_left hc' (by positivity)).trans
    (by rw [mul_left_comm];exact mul_le_mul_of_nonneg_left (hu t ht ht'') (sq_nonneg _))

end LeanLibrary.PeriodicEdges
