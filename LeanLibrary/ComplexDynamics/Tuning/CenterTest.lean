module

public import LeanLibrary.ComplexDynamics.Tuning.TreeTopology

/-! A finite center count test for all closed components whose periods divide a prescribed bound. -/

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

open LeanLibrary.CenterPolynomial

/-- Count actual roots in the marked return locus. The target map
does not occur in this set. -/
def returnCountSet (α β : ℝ) (m : ℕ) (w : ℂ) (N : ℕ) :=
  returnLocus α β m w ∩ returnCenters ((m+1)*N)

theorem center_as_value (c : ℂ) (N : ℕ) :
    c ∈ returnCenters N ↔ IsPeriodicPt (quadraticMap c) N c := by
  have he : quadraticMap c 0 = c := by simp [quadraticMap]
  constructor
  · intro hc
    have hu := (show IsPeriodicPt (quadraticMap c) N 0 from hc).apply_iterate 1
    rwa [iterate_one,he] at hu
  intro hc
  change (quadraticMap c)^[N] 0 = 0
  have hu : quadraticMap c ((quadraticMap c)^[N] 0) = c := by
    rw [← iterate_succ_apply' (quadraticMap c) N 0,iterate_succ_apply,he,hc.eq]
  exact sq_eq_zero_iff.mp (add_left_injective c (hu.trans (zero_add c).symm))

theorem StraightensTo.center_iff (he : StraightensTo α β m w c d) (h : Seed α β m w J)
    (N : ℕ) : c ∈ returnCenters ((m+1)*N) ↔ d ∈ returnCenters N := by
  rw [center_as_value,center_as_value]
  simpa only [Nat.zero_div,iterate_zero_apply] using he.postcritical h 0 N

theorem return_center_component {N : ℕ} (hN : 0 < N) (hd : d ∈ returnCenters N) :
    ∃ k D, k ∣ N ∧ IsComponent k D ∧ d ∈ D := by
  have hp : IsPeriodicPt (quadraticMap d) N 0 := hd
  let k := minimalPeriod (quadraticMap d) 0
  have hk : 0 < k := hp.minimalPeriod_pos hN
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have ha : Attracts k d 0 := by
    refine ⟨hk,rfl,?_⟩
    rw [hl,value,iterate_succ,deriv_comp _ (((differentiable_quadraticMap d).iterate _) _)
      (differentiable_quadraticMap d _),deriv_quadraticMap]
    simp
  have hm : d ∈ locus k := ⟨_,ha⟩
  exact ⟨k,_,isPeriodicPt_iff_minimalPeriod_dvd.mp hp,⟨d,hm,rfl⟩,mem_connectedComponentIn hm⟩

theorem Seed.center_image (h : Seed α β m w J) {N : ℕ} (hN : 0 < N)
    (hex : ∀ d ∈ returnCenters N, ∃ c, StraightensTo α β m w c d) :
    (returnCountSet α β m w N).Finite ∧ 2^(N-1) ≤ (returnCountSet α β m w N).ncard ∧
    ((returnCountSet α β m w N).ncard ≤ 2^(N-1) ↔
      ∀ d ∈ returnCenters N, ∃! c, StraightensTo α β m w c d) := by
  classical
  let A := returnCountSet α β m w N
  let f := fun c => if hc : c ∈ returnLocus α β m w then
    (parameter h.wake ⟨c,hc⟩ : ℂ) else 0
  have hv (c : ℂ) (hc : c ∈ A) : StraightensTo α β m w c (f c) := by
    dsimp only [f]
    rw [dite_eq_left hc.1]
    exact parameter_spec h.wake ⟨c,hc.1⟩
  have hs (d : ℂ) (hd : d ∈ returnCenters N) (c : ℂ) (he : StraightensTo α β m w c d) :
      c ∈ A ∧ f c = d := by
    have hc : c ∈ A := ⟨he.source h.wake,(he.center_iff h N).mpr hd⟩
    exact ⟨hc,(hv c hc).unique h.wake he⟩
  have hi : f '' A = returnCenters N := by
    apply Subset.antisymm
    · rintro _ ⟨c,hc,rfl⟩
      exact ((hv c hc).center_iff h N).mp hc.2
    intro d hd
    obtain ⟨c,hc⟩ := hex d hd
    exact ⟨c,hs d hd c hc⟩
  have hf : A.Finite :=
    (center_count (Nat.mul_pos (Nat.succ_pos m) hN)).1.subset inter_subset_right
  have he : (f '' A).ncard = 2^(N-1) := hi ▸ (center_count hN).2
  have hg := Set.ncard_image_le (f:=f) hf
  refine ⟨hf,he.symm.le.trans hg,?_,?_⟩
  · intro hu d hd
    have hj := (Set.ncard_image_iff hf).mp (le_antisymm hg (hu.trans he.symm.le))
    obtain ⟨c,hc⟩ := hex d hd
    refine ⟨c,hc,fun a ha => ?_⟩
    exact hj (hs d hd a ha).1 (hs d hd c hc).1 ((hs d hd a ha).2.trans (hs d hd c hc).2.symm)
  · intro hu
    have hj : InjOn f A := by
      intro c hc d hd he
      have hh := hv c hc
      rw [he] at hh
      exact (hu _ (((hv d hd).center_iff h N).mp hd.2)).unique hh (hv d hd)
    exact (Set.ncard_image_iff hf).mpr hj |>.symm.le.trans he.le

/-- For a fixed N it suffices to realize each primitive center of
period dividing N at least once and to bound one count of parameters
given by a critical equation and the marked return tests. -/
theorem Seed.center_criterion (h : Seed α β m w J) {N : ℕ} (hN : 0 < N) :
    (∀ n : ℕ, n ∣ N → ∀ D, IsComponent n D → ∀ d ∈ closure D,
      ∃! c, StraightensTo α β m w c d) ↔
    ((∀ k : ℕ, k ∣ N → ∀ K, IsComponent k K → ¬ IsSatellite k K → ∀ a ∈ K,
      minimalPeriod (quadraticMap a) 0 = k → ∃ c, StraightensTo α β m w c a) ∧
      (returnCountSet α β m w N).ncard ≤ 2^(N-1)) := by
  constructor
  · intro hu
    have hc (d : ℂ) (hd : d ∈ returnCenters N) : ∃! c, StraightensTo α β m w c d := by
      obtain ⟨k,K,hk,hK,ha⟩ := return_center_component hN hd
      exact hu k hk K hK d (subset_closure ha)
    exact ⟨fun k hk K hK _ a ha _ => (hu k hk K hK a (subset_closure ha)).exists,
      (h.center_image hN fun d hd => (hc d hd).exists).2.2.mpr hc⟩
  rintro ⟨hex,hb⟩
  have hs (d : ℂ) (hd : d ∈ returnCenters N) : ∃ c, StraightensTo α β m w c d := by
    obtain ⟨n,D,hn,hD,hy⟩ := return_center_component hN hd
    obtain ⟨k,K,a,hk,hK,hp,ha,hc,he⟩ := h.primitive_count hD
    have hm : (fiber α β m w a).Nonempty := hex k (hk.trans hn) K hK hp a ha hc
    apply (Set.ncard_pos (h.finite_fiber hD (subset_closure hy))).mp
    rw [he d (subset_closure hy)]
    exact (Set.ncard_pos (h.finite_fiber hK (subset_closure ha))).mpr hm
  have hu := (h.center_image hN hs).2.2.mp hb
  intro n hn D hD d hd
  obtain ⟨k,K,a,hk,hK,_,_,hp,he⟩ := h.primitive_count hD
  have hper : a ∈ returnCenters N :=
    (isPeriodicPt_iff_minimalPeriod_dvd.mpr (hp ▸ hk.trans hn) :
      IsPeriodicPt (quadraticMap a) N 0).eq
  exact fiber_one_iff.mp ((he d hd).trans (fiber_one_iff.mpr (hu a hper)))

end LeanLibrary.Tuning
