module

public import LeanLibrary.ComplexDynamics.Tuning.FastAngles

/-! Exponential form of recurrent backward power orbits. -/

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


private theorem log_small_power (hu : ∀ n, ‖U n‖ = 1)
    (he : ∀ n, U (n+1)^m = U n) (hl : Tendsto U atTop (𝓝 1)) :
    ∀ᶠ n in atTop, (m:ℂ)*Complex.log (U (n+1)) = Complex.log (U n) := by
  have ht := ((hl.clog Complex.one_mem_slitPlane).comp
    (tendsto_add_atTop_nat 1)).const_mul (m:ℂ)
  rw [Complex.log_one,mul_zero] at ht
  filter_upwards [ht.norm.eventually (gt_mem_nhds (by simpa using Real.pi_pos :
    ‖(0:ℂ)‖ < Real.pi))] with n hn
  have hh := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hn)
  have he' := Complex.log_exp hh.1 hh.2.le
  simp only [comp_apply,Complex.exp_nat_mul,Complex.exp_log
    (norm_ne_zero_iff.mp ((hu _).trans_ne one_ne_zero)),he] at he'
  exact he'.symm

/-- An asymptotically stationary inverse orbit of the power map is
eventually an exact exponential arc ending at a fixed direction. -/
theorem inverse_power_arc (hm : 1 < m) (hu : ∀ n, ‖U n‖ = 1)
    (he : ∀ n, U (n+1)^m = U n)
    (hl : Tendsto (fun n => U n ^ m - U n) atTop (𝓝 0)) :
    ∃ v A : ℂ, ‖v‖ = 1 ∧ v^m = v ∧ A.re = 0 ∧
      ∀ᶠ n : ℕ in atTop, U n = v * Complex.exp (A/(m:ℂ)^n) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have hl' : 0 < l := by omega
  have hn : (l:ℂ) ≠ 0 := by exact_mod_cast hl'.ne'
  have hm' : (l.succ:ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero l)
  have ht : Tendsto (fun n => U n ^ l) atTop (𝓝 1) := by
    rw [← tendsto_sub_nhds_zero_iff,tendsto_zero_iff_norm_tendsto_zero]
    rw [tendsto_zero_iff_norm_tendsto_zero] at hl
    exact hl.congr fun n => by rw [pow_succ,← sub_one_mul,norm_mul,hu,mul_one]
  have hs := log_small_power (U := fun n => U n ^ l) (m := l.succ)
    (fun n => by rw [norm_pow,hu,one_pow]) (fun n => by rw [pow_right_comm,he]) ht
  obtain ⟨k,hk⟩ := eventually_atTop.mp hs
  let L (n : ℕ) := Complex.log (U n ^ l)/(l:ℂ)
  have hL (n : ℕ) : (L n).re = 0 := by
    simp [L, Complex.div_re, log_re, hu]
  have hstep (n : ℕ) (h : k ≤ n) : (l.succ:ℂ) * L (n+1) = L n := by
    unfold L
    rw [← mul_div_assoc,hk n h]
  let V (n : ℕ) := U n / Complex.exp (L n)
  have hv (n : ℕ) : ‖V n‖ = 1 := by unfold V; rw [norm_div,norm_exp,hu,hL,Real.exp_zero,div_one]
  have hfix (n : ℕ) : (V n)^l.succ = V n := by
    have hh : (V n)^l = 1 := by
      unfold V L
      rw [div_pow,← Complex.exp_nat_mul,mul_div_cancel₀ _ hn,
        Complex.exp_log (pow_ne_zero _ (norm_ne_zero_iff.mp ((hu _).trans_ne one_ne_zero)))]
      exact div_self (pow_ne_zero _ (norm_ne_zero_iff.mp ((hu _).trans_ne one_ne_zero)))
    rw [pow_succ,hh,one_mul]
  let A (n : ℕ) := (l.succ:ℂ)^n * L n
  have heq (n : ℕ) (h : k ≤ n) : V n = V k ∧ A n = A k := by
    induction n, h using Nat.le_induction with
    | base => exact ⟨rfl,rfl⟩
    | succ n h ih =>
      constructor
      · rw [← hfix (n+1),← ih.1]
        unfold V
        rw [div_pow,he,← Complex.exp_nat_mul,hstep n h]
      · rw [← ih.2]
        unfold A
        rw [pow_succ,mul_assoc,hstep n h]
  refine ⟨V k,A k,hv k,hfix k,?_,?_⟩
  · unfold A
    rw [← Nat.cast_pow, mul_re,hL,natCast_im,zero_mul,mul_zero,sub_zero]
  filter_upwards [eventually_ge_atTop k] with n h
  rw [← (heq n h).1,← (heq n h).2]
  unfold A V
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hm'),
    div_mul_cancel₀ _ (Complex.exp_ne_zero _)]

end LeanLibrary.Tuning
