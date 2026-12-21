module

public import LeanLibrary.ComplexDynamics.Tuning.CriticalTimes

/-! Finite algebraic candidate sets for all postcritically finite targets. -/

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

theorem critical_polynomial (j : ℕ) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = 2^j ∧
      ∀ c : ℂ, aeval c P = (quadraticMap c)^[j] c := by
  simpa only [aeval_X] using (orbit_family (X : ℤ[X]) (by simp) j)

theorem Seed.periodic_candidates (h : Seed α β m w J)
    (i j : ℕ) (hj : 0 < j) (hd : IsPeriodicPt (quadraticMap d) j ((quadraticMap d)^[i] d)) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = 2^((m+1)*(i+j)) ∧
      fiber α β m w d ⊆ P.rootSet ℂ := by
  obtain ⟨P,_,hp,he⟩ := critical_polynomial ((m+1)*i)
  obtain ⟨Q,hQ,hq,hf⟩ := critical_polynomial ((m+1)*(i+j))
  have hl : P.natDegree < Q.natDegree := by
    rw [hp,hq]
    exact pow_lt_pow_right₀ (by norm_num) (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos m))
  have hm := hQ.sub_of_left (degree_lt_degree hl)
  refine ⟨_,hm,(natDegree_sub_eq_left_of_natDegree_lt hl).trans hq,?_⟩
  intro c hc
  have hx := StraightensTo.postcritical hc h ((m+1)*i) j
  rw [Nat.mul_div_right _ (Nat.succ_pos m)] at hx
  refine mem_rootSet.mpr ⟨hm.ne_zero,?_⟩
  rw [map_sub,hf,he,Nat.mul_add,add_comm,iterate_add_apply,(hx.mpr hd).eq,sub_self]

theorem Seed.postcritical_finite (h : Seed α β m w J)
    (i j : ℕ) (hj : 0 < j) (hd : IsPeriodicPt (quadraticMap d) j ((quadraticMap d)^[i] d)) :
    (fiber α β m w d).Finite ∧ (fiber α β m w d).ncard ≤ 2^((m+1)*(i+j)) := by
  obtain ⟨P,_,hp,hs⟩ := h.periodic_candidates i j hj hd
  exact ⟨(P.rootSet_finite ℂ).subset hs,(Set.ncard_le_ncard hs (P.rootSet_finite ℂ)).trans
    ((P.ncard_rootSet_le ℂ).trans_eq hp)⟩

/-- At the first entry time, only the plus factor of the last
difference of squares can vanish. If the starting value is periodic,
the critical point itself is the last predecessor. -/
theorem first_relation {i j : ℕ} (hj : 0 < j) (ht : FirstPeriodic c i)
    (hp : IsPeriodicPt (quadraticMap c) j ((quadraticMap c)^[i] c)) :
    (quadraticMap c)^[i+j-1] c = if i = 0 then 0 else -(quadraticMap c)^[i-1] c := by
  have he : (quadraticMap c)^[i+j] c = (quadraticMap c)^[i] c :=
    by rw [add_comm,iterate_add_apply,hp.eq]
  have hu : i+j = (i+j-1)+1 := by omega
  rw [hu,iterate_succ_apply'] at he
  cases i with
  | zero =>
    simp only [↓reduceIte,iterate_zero_apply] at *
    exact sq_eq_zero_iff.mp (add_left_injective c (he.trans (zero_add c).symm))
  | succ i =>
    rw [iterate_succ_apply'] at he
    have hs := add_right_cancel (show _^2 + c = _^2 + c from he)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he|he
    · have hq : IsPeriodicPt (quadraticMap c) j ((quadraticMap c)^[i] c) := by
        change _ = _
        rw [← iterate_add_apply,show j+i = i+1+j-1 by omega,he]
      exact (Nat.not_succ_le_self i (ht.2 (show i ∈ _ from ⟨j,hj,hq⟩))).elim
    simpa using he

theorem first_polynomial (i j : ℕ) (hj : 0 < j) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = 2^(i+j-1) ∧
      ∀ c : ℂ, FirstPeriodic c i → IsPeriodicPt (quadraticMap c) j ((quadraticMap c)^[i] c) →
        c ∈ P.rootSet ℂ := by
  obtain ⟨P,hP,hp,he⟩ := critical_polynomial (i+j-1)
  by_cases hi : i = 0
  · refine ⟨P,hP,hp,fun c ht hv => mem_rootSet.mpr ⟨hP.ne_zero,?_⟩⟩
    rw [he,first_relation hj ht hv,ite_eq_left hi]
  obtain ⟨Q,_,hq,hf⟩ := critical_polynomial (i-1)
  have hl : Q.natDegree < P.natDegree := by
    rw [hp,hq]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  have hm := hP.add_of_left (degree_lt_degree hl)
  refine ⟨P+Q,hm,(natDegree_add_eq_left_of_natDegree_lt hl).trans hp,
    fun c ht hv => mem_rootSet.mpr ⟨hm.ne_zero,?_⟩⟩
  rw [map_add,he,hf,first_relation hj ht hv,ite_eq_right hi,neg_add_cancel]

theorem Seed.first_candidates (h : Seed α β m w J)
    {i j : ℕ} (hj : 0 < j) (ht : FirstPeriodic d i)
    (hd : IsPeriodicPt (quadraticMap d) j ((quadraticMap d)^[i] d)) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = 2^((m+1)*(i+j)-1) ∧
      fiber α β m w d ⊆ P.rootSet ℂ := by
  obtain ⟨P,hP,hp,he⟩ := first_polynomial ((m+1)*i) ((m+1)*j) (Nat.mul_pos (Nat.succ_pos m) hj)
  rw [← Nat.mul_add] at hp
  refine ⟨P,hP,hp,fun c hc => he c ((StraightensTo.first_periodic hc h i).mpr ht) ?_⟩
  apply (StraightensTo.postcritical hc h ((m+1)*i) j).mpr
  rwa [Nat.mul_div_right _ (Nat.succ_pos m)]

theorem Seed.first_bound (h : Seed α β m w J)
    {i j : ℕ} (hj : 0 < j) (ht : FirstPeriodic d i)
    (hd : IsPeriodicPt (quadraticMap d) j ((quadraticMap d)^[i] d)) :
    (fiber α β m w d).ncard ≤ 2^((m+1)*(i+j)-1) := by
  obtain ⟨P,_,hp,hs⟩ := h.first_candidates hj ht hd
  exact (Set.ncard_le_ncard hs (P.rootSet_finite ℂ)).trans ((P.ncard_rootSet_le ℂ).trans_eq hp)

end LeanLibrary.Tuning
