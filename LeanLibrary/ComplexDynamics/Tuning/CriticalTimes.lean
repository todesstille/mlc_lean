module

public import LeanLibrary.ComplexDynamics.Tuning.PrimitiveFibers

/-! Exact postcritical times under straightening of the critical-value phase. -/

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

/-- Repetition at an intermediate time in the return is equivalent
to repetition at the beginning of that block. The separation of phases
is not needed here, only injectivity of the intermediate maps. -/
theorem period_in_block (h : PhaseCycle c K (m+1) x)
    (hc : c ∈ K) (i j : ℕ) :
    IsPeriodicPt (quadraticMap c) ((m+1)*j) ((quadraticMap c)^[i] c) ↔
      IsPeriodicPt ((quadraticMap c)^[m+1]) j (((quadraticMap c)^[m+1])^[i/(m+1)] c) := by
  let z := ((quadraticMap c)^[m+1])^[i/(m+1)] c
  have hi : MapsTo ((quadraticMap c)^[m+1]) K K := image_subset_iff.mp h.onto.subset
  have hz : z ∈ K := hi.iterate _ hc
  have he : (quadraticMap c)^[i] c = (quadraticMap c)^[i%(m+1)] z := by
    unfold z
    rw [← iterate_mul,← iterate_add_apply,Nat.mod_add_div]
  rw [he]
  change (quadraticMap c)^[((m+1)*j)] _ = _ ↔ ((quadraticMap c)^[m+1])^[j] z = z
  rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply,iterate_mul]
  exact (h.simple _ (Nat.mod_lt i (Nat.succ_pos m))).eq_iff (hi.iterate j hz) hz

theorem Seed.no_root_visit (h : Seed α β m w J)
    (hn : 0 < n) (hp : IsPeriodicPt (quadraticMap w) n x) : ¬ VisitsVertex w x := by
  obtain ⟨p,k,z,hp',hk,_,hz,hu⟩ := h.root.2.2
  exact neutral_no_visit hp' (hu.norm'_eq_one hk.ne') ⟨z,hz,rfl⟩ hn hp

theorem StraightensTo.postcritical (he : StraightensTo α β m w c d)
    (h : Seed α β m w J) (i j : ℕ) :
    IsPeriodicPt (quadraticMap c) ((m+1)*j) ((quadraticMap c)^[i] c) ↔
      IsPeriodicPt (quadraticMap d) j ((quadraticMap d)^[i/(m+1)] d) := by
  by_cases hj : j = 0
  · subst j
    simp [IsPeriodicPt,IsFixedPt]
  rcases he with ⟨rfl,rfl⟩|⟨hne,hc,y,U,D,V,M,H,hH⟩
  · exact iff_of_false
      (fun hp => h.no_root_visit (Nat.mul_pos (Nat.succ_pos m) (Nat.pos_of_ne_zero hj)) hp ⟨i,rfl⟩)
      (fun hp => neutral_no_visit one_pos norm_one cusp_label (Nat.pos_of_ne_zero hj) hp
        ⟨i/(m+1),rfl⟩)
  have ho := (((return_locus_iff h.wake).mp hc).resolve_left hne).1
  have ht := (M.tests h.wake ho).1.mp hc
  have hs := trapped_cycle M.piece
  have hi := image_subset_iff.mp hs.onto.subset
  have hv := value_normalization M.thick ht hH.topological
  have ha (k : ℕ) : H (((quadraticMap c)^[m+1])^[k] c) = (quadraticMap d)^[k] d := by
    obtain ⟨_,_,hi',hu⟩ := conjugate_power hH.topological
      ((differentiable_quadraticMap c).iterate _).continuous hi k
    exact (hu c (hi' ht)).trans (congrArg _ hv)
  rw [period_in_block hs ht]
  change _ = _ ↔ _ = _
  rw [← H.injective.eq_iff,← iterate_add_apply,ha,ha,iterate_add_apply]

/-- Least entry time of the **critical value** into a periodic orbit.
The critical point precedes that value by one iterate. -/
def FirstPeriodic (c : ℂ) (i : ℕ) : Prop :=
  IsLeast {k | (quadraticMap c)^[k] c ∈ periodicPts (quadraticMap c)} i

theorem StraightensTo.periodic_time (he : StraightensTo α β m w c d)
    (h : Seed α β m w J) (i : ℕ) :
    (quadraticMap c)^[i] c ∈ periodicPts (quadraticMap c) ↔
      (quadraticMap d)^[i/(m+1)] d ∈ periodicPts (quadraticMap d) := by
  constructor
  · rintro ⟨j,hj,hp⟩
    exact ⟨j,hj,(he.postcritical h i j).mp (hp.const_mul _)⟩
  · rintro ⟨j,hj,hp⟩
    exact ⟨_,Nat.mul_pos (Nat.succ_pos m) hj,(he.postcritical h i j).mpr hp⟩

theorem StraightensTo.first_periodic (he : StraightensTo α β m w c d)
    (h : Seed α β m w J) (i : ℕ) :
    FirstPeriodic c ((m+1)*i) ↔ FirstPeriodic d i := by
  have ha (j : ℕ) := he.periodic_time h ((m+1)*j)
  simp only [Nat.mul_div_right _ (Nat.succ_pos m)] at ha
  constructor
  · intro hc
    exact ⟨(ha i).mp hc.1,fun j hj => Nat.le_of_mul_le_mul_left
      (hc.2 (show _ ∈ {k | (quadraticMap c)^[k] c ∈ periodicPts (quadraticMap c)}
        from (ha j).mpr hj)) (Nat.succ_pos m)⟩
  · intro hd
    refine ⟨(ha i).mpr hd.1,fun j hj => ?_⟩
    exact (Nat.mul_le_mul_left _ (hd.2 ((he.periodic_time h j).mp hj))).trans (Nat.mul_div_le j _)

/-- The only possible loss of the period factor is an orbit at the
old marked vertex. Its image is fixed by the straightened map. -/
theorem StraightensTo.eventual_period (he : StraightensTo α β m w c d)
    (h : Seed α β m w J) (i : ℕ) (hn : 0 < n)
    (hp : minimalPeriod (quadraticMap d) ((quadraticMap d)^[i] d) = n) :
    let z := (quadraticMap c)^[(m+1)*i] c
    minimalPeriod (quadraticMap c) z = (m+1)*n ∨
      (n = 1 ∧ z = wakeMark α c ∧ minimalPeriod (quadraticMap c) z ∣ m+1) := by
  have hd : IsPeriodicPt (quadraticMap d) n ((quadraticMap d)^[i] d) :=
    hp ▸ isPeriodicPt_minimalPeriod _ _
  have hx (j : ℕ) := he.postcritical h ((m+1)*i) j
  rw [Nat.mul_div_right _ (Nat.succ_pos _)] at hx
  have hu := (hx n).mpr hd
  let z := (quadraticMap c)^[(m+1)*i] c
  have hc : c ≠ w := by
    rintro rfl
    exact h.no_root_visit (Nat.mul_pos (Nat.succ_pos _) hn) hu ⟨_,rfl⟩
  obtain ⟨_,hr,_,U,_,_,M,_⟩ := he.resolve_left (fun k => hc k.1)
  have ho := (((return_locus_iff h.wake).mp hr).resolve_left hc).1
  have ht := (M.tests h.wake ho).1.mp hr
  have hs := trapped_cycle M.piece
  have hi : MapsTo ((quadraticMap c)^[m+1]) _ _ := image_subset_iff.mp hs.onto.subset
  have hz : z ∈ trapped c (m+1) U := by
    unfold z
    rw [iterate_mul]
    exact hi.iterate i ht
  by_cases hv : z = wakeMark α c
  · have hh : IsPeriodicPt (quadraticMap c) (m+1) z := hv.symm ▸ hs.fixed
    have hh' : IsPeriodicPt (quadraticMap c) ((m+1)*1) z := by rwa [mul_one]
    exact Or.inr ⟨hp.symm.trans (minimalPeriod_eq_one_iff_isFixedPt.mpr ((hx 1).mp hh')),
      hv,isPeriodicPt_iff_minimalPeriod_dvd.mp hh⟩
  left
  have ha := phase_divides hs hz hv (isPeriodicPt_minimalPeriod _ _).eq
  have hh : minimalPeriod ((quadraticMap c)^[m+1]) z =
      minimalPeriod (quadraticMap d) ((quadraticMap d)^[i] d) := by
    apply minimalPeriod_eq_minimalPeriod_iff.mpr
    intro j
    rw [← hx j]
    change _ = _ ↔ (quadraticMap c)^[(m+1)*j] z = z
    rw [iterate_mul]
  rw [hp,minimalPeriod_iterate_eq_div_gcd (Nat.succ_ne_zero _),Nat.gcd_eq_right ha] at hh
  exact (Nat.mul_div_cancel' ha).symm.trans (congrArg ((m+1)*·) hh)

end LeanLibrary.Tuning
