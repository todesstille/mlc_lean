module

public import LeanLibrary.ComplexDynamics.Tuning.PullCycle
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! A finite critical orbit excludes every neutral cycle, including irrational ones. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.ReturnFilledSet LeanLibrary.ExteriorLogarithm
open LeanLibrary.WakePeriods LeanLibrary.ReturnConnectivity LeanLibrary.MarkedWake
open LeanLibrary.MilnorGeometry LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.MilnorUniformization
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.ParabolicRoots
open LeanLibrary.HyperbolicLanding LeanLibrary.ReturnMembership LeanLibrary.MovingReturnBoundary
open LeanLibrary.CharacteristicGap LeanLibrary.FourRayReturn LeanLibrary.TrappedReturn
open LeanLibrary.WakeBoundary LeanLibrary.ReturnLocus LeanLibrary.WindowTransport
open LeanLibrary.ProperComponent LeanLibrary.PrimitiveParameter

variable {c d w t : ℂ} {m n : ℕ} {α β : ℝ} {D J : Set ℂ} {F : ℂ → ℂ}

open LeanLibrary.MarkedStraightening LeanLibrary.PhaseCoincidence
open LeanLibrary.ClosedComponents LeanLibrary.HyperbolicBoundary

open Polynomial

section IntegralOrbit
variable {R : Type} [CommRing R] [IsDomain R] [Algebra R ℂ]

theorem orbit_family (A : R[X]) (ha : A.natDegree ≤ 1) (j : ℕ) :
    ∃ P : R[X], P.Monic ∧ P.natDegree = 2^j ∧
      ∀ u : ℂ, aeval u P = (quadraticMap (aeval u A))^[j] u := by
  induction j with
  | zero => exact ⟨X,monic_X,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨P,hP,hp,he⟩ := ih
    have hg : (P^2).natDegree = 2^(j+1) := by rw [natDegree_pow,hp,pow_succ,mul_comm]
    have hl : A.natDegree < (P^2).natDegree := by
      rw [hg]
      exact lt_of_le_of_lt ha (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _))
    exact ⟨P^2+A,(hP.pow 2).add_of_left (degree_lt_degree hl),
      (natDegree_add_eq_left_of_natDegree_lt hl).trans hg,
      fun u => by rw [map_add,map_pow,he,iterate_succ_apply']; rfl⟩

theorem orbit_equation (A : R[X]) (ha : A.natDegree ≤ 1) (u : ℂ) (j : ℕ) :
    ∃ P : R[X], P.Monic ∧ P.natDegree = 2^j ∧
      aeval u P = (quadraticMap (aeval u A))^[j] u := by
  obtain ⟨P,hP,hp,he⟩ := orbit_family A ha j
  exact ⟨P,hP,hp,he u⟩

theorem integral_of_repetition (A : R[X]) (ha : A.natDegree ≤ 1) {u : ℂ}
    (hc : aeval u A = c) {i j : ℕ} (hij : i < j)
    (he : (quadraticMap c)^[j] u = (quadraticMap c)^[i] u) : IsIntegral R u := by
  obtain ⟨P,hP,hp,hu⟩ := orbit_equation A ha u i
  obtain ⟨Q,hQ,hq,hv⟩ := orbit_equation A ha u j
  have hl : P.natDegree < Q.natDegree := by
    rw [hp,hq]
    exact pow_lt_pow_right₀ (by norm_num) hij
  refine ⟨Q-P,hQ.sub_of_left (degree_lt_degree hl),?_⟩
  change aeval u (Q-P) = 0
  rw [map_sub,hu,hv,hc,he,sub_self]

end IntegralOrbit

theorem integral_cycle (hc : IsIntegral ℤ c) (hn : 0 < n) (hp : IsPeriodicPt (quadraticMap c) n z) :
    IsIntegral ℤ z := by
  let a : integralClosure ℤ ℂ := ⟨c,(mem_integralClosure_iff _ _).mpr hc⟩
  apply isIntegral_trans (A:=integralClosure ℤ ℂ)
  exact integral_of_repetition (Polynomial.C a) (by simp) (u:=z)
    (show aeval z (Polynomial.C a) = c by rw [aeval_C]; rfl) hn hp.eq

theorem integral_derivative (hc : IsIntegral ℤ c) (hz : IsIntegral ℤ z) (n : ℕ) :
    IsIntegral ℤ (deriv ((quadraticMap c)^[n]) z) := by
  induction n generalizing z with
  | zero => simpa using (isIntegral_one : IsIntegral ℤ (1:ℂ))
  | succ n ih =>
    rw [iterate_succ,deriv_comp _ (((differentiable_quadraticMap c).iterate _) _)
      (differentiable_quadraticMap c _),deriv_quadraticMap]
    exact (ih ((hz.pow 2).add hc)).mul ((show IsIntegral ℤ (2:ℂ) by
      simpa using (isIntegral_intCast (R:=ℤ) (B:=ℂ) 2)).mul hz)

theorem integral_not_neutral (hc : IsIntegral ℤ c) (hn : 0 < n)
    (hp : IsPeriodicPt (quadraticMap c) n z) : ‖value n (c,z)‖ ≠ 1 := by
  intro hu
  have hz := integral_cycle hc hn hp
  have hd : IsIntegral ℤ (value n (c,z) / 2) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    unfold value
    rw [iterate_succ,deriv_comp _ (((differentiable_quadraticMap c).iterate _) _)
      (differentiable_quadraticMap c _),deriv_quadraticMap,
      show ∀ y : ℂ, y * (2*z) / 2 = y*z from fun y => by ring]
    exact (integral_derivative hc ((hz.pow 2).add hc) k).mul hz
  have he := hd.mul (map_isIntegral_int (starRingEnd ℂ) (integral_derivative hc hz n))
  change IsIntegral ℤ (value n (c,z) / 2 * conj (value n (c,z))) at he
  rw [div_mul_eq_mul_div,Complex.mul_conj',hu] at he
  rw [Complex.ofReal_one,one_pow] at he
  obtain ⟨a,ha⟩ := (IsIntegral.mem_range_ratCast_iff (x:=(1:ℂ)/2) he).mp ⟨1/2,by norm_num⟩
  have ha' : a * 2 = 1 := by
    have hu : (a : ℂ) * 2 = 1 := by rw [ha]; norm_num
    exact_mod_cast hu
  omega

/-- A neutral orbit and a critical orbit eventually hitting any
periodic point cannot coexist. The critical relation makes c integral.
Half the multiplier times its conjugate would then make 1/2 integral. -/
theorem neutral_no_visit (hn : 0 < n) (ht : ‖t‖ = 1)
    (hr : LeanLibrary.ClosedComponents.Realizes n c t)
    (hm : 0 < m) (hp : IsPeriodicPt (quadraticMap c) m x) : ¬ VisitsVertex c x := by
  rintro ⟨i,hi⟩
  have hc : IsIntegral ℤ c := integral_of_repetition (X : ℤ[X]) (by simp) (aeval_X c)
    (show i < m+i by omega) (by rw [iterate_add_apply,hi,hp.eq])
  obtain ⟨z,hz,hv⟩ := hr
  exact integral_not_neutral hc hn (hz ▸ isPeriodicPt_minimalPeriod _ _) (hv ▸ ht)

end LeanLibrary.Tuning
