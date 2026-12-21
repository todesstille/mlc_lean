module

public import LeanLibrary.ComplexDynamics.Tuning.ComponentFibers

/-! Multiplicities of the actual straightening fibers reduce to primitive centers. -/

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

theorem Seed.same_count (h : Seed α β m w J) (hD : IsComponent n D)
    (hc : c ∈ closure D) (hd : d ∈ closure D) :
    (fiber α β m w c).ncard = (fiber α β m w d).ncard := by
  obtain ⟨_,_,hb⟩ := h.parallel_sections hD hc
  simpa only [Set.ncard_univ,Nat.card_coe_set_eq] using (hb ⟨d,hd⟩).ncard_eq

theorem center_exists (hD : IsComponent n D) :
    ∃ c ∈ D, minimalPeriod (quadraticMap c) 0 = n := by
  have hn := positive hD
  obtain ⟨a,ha,rfl⟩ := hD
  exact (unique_center hn ha).exists

/-- Descend through all satellite parents. The period of the primitive
ancestor divides the original period, with no bound on the depth. -/
theorem Seed.primitive_count (h : Seed α β m w J) (hD : IsComponent n D) :
    ∃ k K a, k ∣ n ∧ IsComponent k K ∧ ¬ IsSatellite k K ∧
      a ∈ K ∧ minimalPeriod (quadraticMap a) 0 = k ∧
      ∀ d ∈ closure D, (fiber α β m w d).ncard = (fiber α β m w a).ncard := by
  induction n using Nat.strong_induction_on generalizing D with
  | ind n ih =>
    by_cases hs : IsSatellite n D
    · obtain ⟨q,A,hq,hA,z,ha,hd⟩ := hs
      obtain ⟨k,K,a,hk,hK,hn,hc,hp,he⟩ := ih q hq hA
      obtain ⟨_,_,_,_,_,l,_,_,_,_,_,_,hl,_⟩ :=
        contact_of_intersection hA hD hq (c:=z) ⟨ha,hd⟩
      exact ⟨k,K,a,hk.trans ⟨l,hl⟩,hK,hn,hc,hp,fun _ hy =>
        (h.same_count hD hy hd).trans (he z ha)⟩
    obtain ⟨a,ha,hp⟩ := center_exists hD
    exact ⟨n,D,a,dvd_refl _,hD,hs,ha,hp,fun _ hd => h.same_count hD hd (subset_closure ha)⟩

theorem fiber_one_iff :
    (fiber α β m w d).ncard = 1 ↔ ∃! c, StraightensTo α β m w c d := by
  rw [Set.ncard_eq_one]
  exact exists_congr fun _ => Set.eq_singleton_iff_unique_mem

theorem Seed.primitive_test (h : Seed α β m w J) :
    (∀ n D, IsComponent n D → ∀ d ∈ closure D, ∃! c, StraightensTo α β m w c d) ↔
    (∀ k K, IsComponent k K → ¬ IsSatellite k K → ∀ a ∈ K,
      minimalPeriod (quadraticMap a) 0 = k → ∃! c, StraightensTo α β m w c a) := by
  refine ⟨fun h k K hk _ a ha _ => h k K hk a (subset_closure ha),?_⟩
  intro hc n D hD d hd
  obtain ⟨k,K,a,_,hK,hn,ha,hp,he⟩ := h.primitive_count hD
  exact fiber_one_iff.mp ((he d hd).trans (fiber_one_iff.mpr (hc k K hK hn a ha hp)))

/-- Identification of the finite candidate set in the original plane.
The critical point, with its exact period, is used on both sides. -/
theorem StraightensTo.center_period (he : StraightensTo α β m w c d)
    (hD : IsComponent n D) (hd : d ∈ D) (hp : minimalPeriod (quadraticMap d) 0 = n) :
    minimalPeriod (quadraticMap c) 0 = (m+1)*n := by
  obtain ⟨g,hg⟩ := uniformization_closed hD
  have hm := (critical_center (positive hD) (hg.inside.locus_subset hd)
    (fun _ hz => mu_eq hz)).mpr hp
  have hz := hg.inside.left hd
  rw [hm] at hz
  have hl := (hg.multiplier 0 (by simp [closedDisk]) zero_ne_one _ (subset_closure hd)).mpr hz
  have hc : c ≠ w := by
    intro hw
    rw [he.cusp.mpr hw] at hl
    exact zero_ne_one (unique_label (positive hD) one_pos (by simp [closedDisk])
      (by simp [closedDisk]) hl cusp_label).2
  obtain ⟨z,hz,hv⟩ := he.lift_label hc (positive hD) (by simp [closedDisk]) hl
  have ha : Attracts ((m+1)*n) c z :=
    ⟨Nat.mul_pos (Nat.succ_pos m) (positive hD),hz,by simp [hv]⟩
  exact (critical_center ha.pos ⟨z,ha⟩ (fun _ ht => mu_eq ht)).mp ((mu_eq ha).trans hv)

end LeanLibrary.Tuning
