module

public import LeanLibrary.ComplexDynamics.Tuning.Substitution
public import Mathlib.Algebra.FreeMonoid.Basic

/-! The free monoid of hyperbolic components indexed by their parabolic roots. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open LeanLibrary.WindowPullback LeanLibrary.ExteriorSector LeanLibrary.InnerDirections
open LeanLibrary.GapComponent LeanLibrary.GapParameters LeanLibrary.ClosedWake
open LeanLibrary.ParabolicRoots LeanLibrary.PeriodicParameterPair LeanLibrary.PrimaryRayPeriod
open LeanLibrary.ParameterRays LeanLibrary.RayExceptions LeanLibrary.WakeBoundary
open LeanLibrary.PeriodicParameterLanding LeanLibrary.FiniteRayCuts LeanLibrary.NestedWakes
open LeanLibrary.ReturnLocus LeanLibrary.OrientedSectors LeanLibrary.PeriodicSpacing
open LeanLibrary.UnitFractionOrbit LeanLibrary.CharacteristicPair

open LeanLibrary.FiniteExceptions LeanLibrary.CenterRootBijection LeanLibrary.ParabolicAccessPeriod
open LeanLibrary.ParameterFibers LeanLibrary.SatelliteWakeMark

open LeanLibrary.WindowFrontier LeanLibrary.CanonicalRays LeanLibrary.SectorCuts LeanLibrary.MinimumArc
open LeanLibrary.OrbitTurnSum LeanLibrary.TrappedReturn LeanLibrary.ParabolicWake
open LeanLibrary.RationalLanding LeanLibrary.FiniteClusterLimit LeanLibrary.RayPersistence
open LeanLibrary.MilnorGeometry LeanLibrary.ClosedRay LeanLibrary.QuadraticRigidity

namespace Root

variable {P Q : Root}

theorem ray_ext (h : P ≠ cusp) (g : Q ≠ cusp) (he : ∀ i, bit h false i = bit g false i) :
    P = Q := by
  suffices ray h false = ray g false by
    have hl := (ray_mem h false).1
    rw [this] at hl
    exact point_injective (parameter_landing_unique hl (ray_mem g false).1)
  obtain ⟨s,hs,hs'⟩ := normalized_direction (show ‖ray h false‖ = 1 from direction_norm _)
  obtain ⟨t,ht,ht'⟩ := normalized_direction (show ‖ray g false‖ = 1 from direction_norm _)
  suffices s = t by rw [← hs',← ht',this]
  by_contra hn
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1 / dist s t) (show (1:ℝ) < 2 by norm_num)
  apply (binary_precision (k := k) hs ht ?_).not_ge
  · exact ((div_lt_iff₀' (by positivity)).mpr ((div_lt_iff₀ (dist_pos.mpr hn)).mp hk)).le
  intro i _
  rw [hs',ht']
  exact he i

/-- Two decompositions of a bit position give the same physical root. -/
theorem tune_assoc (P Q R : Root) : (P.tune Q).tune R = P.tune (Q.tune R) := by
  by_cases h : P = cusp
  · simp [h]
  by_cases g : Q = cusp
  · simp [g]
  by_cases f : R = cusp
  · simp [f]
  apply ray_ext (nonunit_tune (nonunit_tune h Q) R) (nonunit_tune h (Q.tune R))
  intro n
  let l := n / P.time / Q.time
  let k := (n / P.time) % Q.time
  let i := n % P.time
  have hi : i < P.time := Nat.mod_lt _ P.positive
  have hk : k < Q.time := Nat.mod_lt _ Q.positive
  have hki : P.time*k+i < (P.tune Q).time := by
    rw [tune_time]
    have := Nat.mul_le_mul_left P.time (show k+1 ≤ Q.time from hk)
    rw [Nat.mul_succ] at this
    omega
  have hn : P.time*(Q.time*l+k)+i = n := by
    rw [show Q.time*l+k = n/P.time from Nat.div_add_mod _ _]
    exact Nat.div_add_mod _ _
  have hn' : (P.tune Q).time*l+(P.time*k+i) = n := by
    rw [tune_time,← hn]
    ring
  calc
    _ = bit (nonunit_tune h Q) (bit f false l) (P.time*k+i) := by
      conv_lhs => rw [← hn']
      exact bit_substitution _ _ _ _ _ hki
    _ = bit h (bit g (bit f false l) k) i := bit_substitution _ _ _ _ _ hi
    _ = bit h (bit (nonunit_tune g R) false (Q.time*l+k)) i := by
      rw [bit_substitution g f _ _ _ hk]
    _ = _ := by
      conv_rhs => rw [← hn]
      exact (bit_substitution _ _ _ _ _ hi).symm

instance : Monoid Root where
  mul := tune
  one := cusp
  mul_assoc := tune_assoc
  one_mul := cusp_tune
  mul_one := tune_cusp

theorem evaluate_append (ps qs : List {P : Root // P.Atom}) :
    evaluate (ps ++ qs) = (evaluate ps).tune (evaluate qs) := by
  induction ps with
  | nil => simp [evaluate]
  | cons p ps ih => rw [List.cons_append,evaluate,ih,evaluate,tune_assoc]

/-- Milnor 8.2 for the product of hyperbolic components. The generators
are precisely those which have no nontrivial tuning factorization. -/
def freeTuning : FreeMonoid {P : Root // P.Atom} ≃* Root where
  toEquiv := FreeMonoid.toListEquiv.trans words
  map_mul' p q := evaluate_append p.toList q.toList

theorem prime_time (n : ℕ) (hp : n.Prime) : ∃ P : Root, P.time = n := by
  obtain ⟨hf,he⟩ := milnor_count hp.pos
  have hn := hp.two_le
  have hl : 1 < (exceptionSet n).ncard := by
    rw [he]
    exact one_lt_pow₀ (by decide) (by omega)
  by_contra h
  apply hl.not_ge
  have hc : ∀ c ∈ exceptionSet n, c = 1/4 := by
    rintro c ⟨k,S,hd,hr⟩
    rcases (Nat.dvd_prime hp).mp hd with rfl|rfl
    · exact one_cusp hr.2.2
    exact (h ⟨⟨c,k,hr.2.2⟩,rfl⟩).elim
  exact (Set.ncard_le_one_iff hf).mpr (fun hx hy => (hc _ hx).trans (hc _ hy).symm)

theorem noncommuting : ∃ P Q : Root, P.tune Q ≠ Q.tune P := by
  obtain ⟨P,hP⟩ := prime_time 2 (by decide)
  obtain ⟨Q,hQ⟩ := prime_time 3 (by decide)
  refine ⟨P,Q,fun he => ?_⟩
  rcases prefix_comparable he with ⟨R,hr⟩|⟨R,hr⟩
  · rw [← hr,tune_time,hP] at hQ
    omega
  · rw [← hr,tune_time,hQ] at hP
    omega

end Root

end LeanLibrary.Tuning
