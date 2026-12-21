module

public import LeanLibrary.ComplexDynamics.Tuning.SlowWinding

/-! Uniform logarithmic winding bound for exterior inverse orbits. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalCoordinate LeanLibrary.ExternalEscape
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding LeanLibrary.RayReturn LeanLibrary.CanonicalRays
open LeanLibrary.RayOmission LeanLibrary.RayTestDisk LeanLibrary.DiskOmission
open LeanLibrary.FundamentalRayArc LeanLibrary.ExteriorCollar
open LeanLibrary.ClosedRay LeanLibrary.RayExceptions LeanLibrary.RayPersistence

variable {g B : ℂ → ℂ} {c x u v z w : ℂ} {D t r s ε : ℝ} {i j k n m N : ℕ}

open LeanLibrary.QuadraticRigidity LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster
open LeanLibrary.PeriodicLanding LeanLibrary.RepellingDisk
variable {p q : ℕ} {a : ℂ} {Z U : ℕ → ℂ}

open LeanLibrary.TrappedReturn LeanLibrary.JuliaExpansion

variable {A : ℂ} {δ : ℝ} {Y : ℕ → ℂ}
open LeanLibrary.HyperbolicComponents

private theorem orbit_rate (hp : 0 < p) (hq : 0 < q)
    (hx : (quadraticMap c)^[p] x = x) (hr : 1 < ‖value p (c,x)‖)
    (ht : Tendsto Z atTop (𝓝 x)) (ho : ∀ n, Z n ∈ outside c)
    (he : ∀ n, (quadraticMap c)^[p*q] (Z (n+1)) = Z n) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * |Real.log ‖Z n-x‖|) atTop
      (𝓝 (q*Real.log ‖value p (c,x)‖)) := by
  obtain ⟨hh,hv⟩ := period_power hp (dvd_mul_right p q) hx
  rw [Nat.mul_div_cancel_left _ hp] at hv
  have hn : ∀ n, Z n ≠ x := fun n h =>
    outside_iff.mp (ho n) (h.symm ▸ cycle_filled hp hx)
  have ha : value (p*q) (c,x) ≠ 0 := hv.trans_ne (pow_ne_zero _ (norm_pos_iff.mp
    (zero_lt_one.trans hr)))
  have hs := backward_scale (((differentiable_quadraticMap c).iterate (p*q)) x).hasDerivAt
    hh ha (tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall hn⟩) hn he
  change Tendsto _ _ (𝓝 (Real.log ‖value (p*q) (c,x)‖)) at hs
  rw [hv,norm_pow,Real.log_pow] at hs
  have hl := hs.abs
  rw [abs_of_pos (mul_pos (Nat.cast_pos.mpr hq) (Real.log_pos hr))] at hl
  exact hl.congr fun n => by rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]

/-- Uniform in the stride q, the parameter and the approach angle.
The additive constant may depend on the orbit. -/
theorem slow_orbit (hp : 0 < p) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {g B : ℂ → ℂ} {c x v : ℂ} {q : ℕ} {Z : ℕ → ℂ},
      ExteriorChart c g → diskLog g x B → 0 < q → (quadraticMap c)^[p] x = x →
      1 < ‖value p (c,x)‖ → Real.log ‖value p (c,x)‖ < δ →
      Tendsto Z atTop (𝓝 x) → (∀ n, Z n ∈ outside c) →
      (∀ n, (quadraticMap c)^[p*q] (Z (n+1)) = Z n) →
      ‖v‖ = 1 → Tendsto (diskCoord g ∘ Z) atTop (𝓝 v) →
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ‖B (diskCoord g (Z n))‖ ≤ C + ε*(q:ℝ)*n := by
  obtain ⟨δ,hδ,hs⟩ := slow_ray (power_lower hp) hε
  refine ⟨δ,hδ,?_⟩
  intro g B c x v q Z h hb hq hx hr ha ht ho he hv hl
  have hrate := orbit_rate hp hq hx hr ht ho he
  have hpq := Nat.mul_pos hp hq
  obtain ⟨t,U,ht₀,hu,he',hz⟩ := backward_coordinates h hpq ho he
  have hcoord (n : ℕ) : diskCoord g (Z n) = radiusPoint (U n) (rayDepth (2^(p*q)) t n) := by
    rw [← hz]
    exact (inverse_on h).1 (ray_arg (hu n) (rayDepth_pos (power_lower hpq) ht₀ n)).1
  obtain ⟨C,hC⟩ := tilt_orbit h hb hpq ht₀ hu he' (hl.congr hcoord) hv
  let L := raySample B (2^p) t v
  have htlt : ∀ᶠ n : ℕ in atTop, ‖B (diskCoord g (Z n)) - L (q*n)‖ ≤ C := by
    filter_upwards [hC] with n hn
    unfold L
    rw [hcoord,raySample,power_depth]
    exact hn
  have hlin : ∀ᶠ n : ℕ in atTop, |(L (q*n)).re| ≤ δ*(q*n : ℕ) := by
    have hlim : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * (C+t+|Real.log ‖Z n-x‖|)) atTop
        (𝓝 (q*Real.log ‖value p (c,x)‖)) := by
      have hh : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [zero_mul,zero_add,mul_add] using (hh.mul_const (C+t)).add hrate
    filter_upwards [htlt,eventually_gt_atTop 0,hlim.eventually_lt_const
      (mul_lt_mul_of_pos_left ha (Nat.cast_pos.mpr hq))] with n hn hn' hle
    have hne := (inv_mul_lt_iff₀ (Nat.cast_pos.mpr hn')).mp hle
    have hde : depth (diskCoord g (Z n)) ≤ t := by
      rw [hcoord,(ray_arg (hu n) (rayDepth_pos (power_lower hpq) ht₀ n)).2]
      simpa [rayDepth] using rayDepth_le (power_lower hpq) ht₀ (Nat.zero_le n)
    have hmem := coord_maps h (ho n)
    have hb' : (B (diskCoord g (Z n))).re = Real.log ‖Z n-x‖ - depth (diskCoord g (Z n)) := by
      have hnz : Z n ≠ x := fun e => outside_iff.mp (ho n) (e.symm ▸ cycle_filled hp hx)
      rw [← Real.log_exp (B _).re,← norm_exp,hb.2 _ hmem,(inverse_on h).2 (ho n),norm_mul,
        Real.log_mul (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hnz))
          (norm_ne_zero_iff.mpr hmem.2),depth,sub_neg_eq_add]
    have hh := abs_le.mp ((Complex.abs_re_le_norm _).trans hn)
    rw [sub_re,hb'] at hh
    push_cast
    exact abs_le.mpr ⟨by linarith [neg_le_abs (Real.log ‖Z n-x‖),hh.2],
      by linarith [le_abs_self (Real.log ‖Z n-x‖),hh.1,depth_pos hmem]⟩
  obtain ⟨R,hR⟩ := hs h hb hv ht₀ hq hlin
  refine ⟨C+R,?_⟩
  filter_upwards [htlt] with n hn
  have hh := norm_sub_le_norm_sub_add_norm_sub (B (diskCoord g (Z n))) (L (q*n)) 0
  rw [sub_zero,sub_zero] at hh
  have hb' : ‖L (q*n)‖ ≤ R + ε*(q*n : ℕ) := hR _
  push_cast at hb'
  linarith

end LeanLibrary.Tuning
