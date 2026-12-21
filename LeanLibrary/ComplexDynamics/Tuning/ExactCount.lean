module

public import LeanLibrary.ComplexDynamics.Tuning.ReturnRoots

/-! The center count on the marked locus and its consequences for uniqueness. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.Surgery LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.MilnorUniformization
open LeanLibrary.ParabolicRoots LeanLibrary.ReturnLocus LeanLibrary.CenterPolynomial
open LeanLibrary.GapParameters LeanLibrary.PeriodicParameterLanding LeanLibrary.FiniteExceptions
open LeanLibrary.PrimaryRayPeriod LeanLibrary.CenterRootBijection

variable {c d w z : ℂ} {m n k N : ℕ} {α β : ℝ} {D J K : Set ℂ}

theorem vertex_frontier (h : WakeData α β m w) : w ∈ frontier mandelbrotSet := by
  obtain ⟨_,hg⟩ := (root_portrait h).2
  exact (landing_parabolic (Nat.succ_pos m) (period_of_return hg.leftReturn) h.left).1

theorem center_root_membership (h : WakeData α β m w) (hc : CenterRoot c d) :
    c ∈ returnLocus α β m w ↔ d ∈ returnLocus α β m w := by
  obtain ⟨n,K,_,hi,hr⟩ := hc
  by_cases hd : d = w
  · subst d
    have he := order_unique hr.2.2 (root_portrait h).1
    rw [he] at hr
    exact iff_of_true (component_capture hr h (root_portrait h).2.choose_spec (subset_closure hi))
      (return_locus_compact h).2.2
  constructor
  · intro hm
    have hn : c ≠ w := fun he => (vertex_frontier h).2
      (he ▸ locus_interior n (show c ∈ locus n from
        (uniformization_closed hr.1).choose_spec.inside.locus_subset hi))
    obtain ⟨t,ht,hl⟩ := component_label hr.1 hi
    exact capture_by_label h (vertex_frontier h) hm hn hr.1 (subset_closure hi)
      (positive hr.1) ht hl hr.2.1.1
  · intro hm
    obtain ⟨p,k,z,hp,hk,_,hz,hv⟩ := hr.2.2
    have ht : value p (d,z) ∈ closedDisk :=
      mem_closedBall_zero_iff.mpr (primitive_norm hk hv).le
    exact capture_by_label h (vertex_frontier h) hm hd hr.1 hr.2.1.1 hp ht
      ⟨z,hz,rfl⟩ (subset_closure hi)

theorem marked_center_bijection (h : WakeData α β m w) (hn : 0 < N) :
    BijOn rootOfCenter (returnLocus α β m w ∩ returnCenters N)
      (returnLocus α β m w ∩ exceptionSet N) := by
  have he (a r : ℂ) (ha : CenterRoot a r) : rootOfCenter a = r :=
    chosen_center_root ha (fun _ hs => same_center_root hs ha)
  have hf (a : ℂ) (ha : a ∈ returnCenters N) := root_exists_for_center hn ha (fun _ => center_locus)
  have hb := root_bijection hf (fun _ hr => center_of_root hr) he (fun _ _ _ => same_root_center)
  constructor
  · rintro a ⟨h1,h2⟩
    obtain ⟨r,hr,ha⟩ := hf a h2
    rw [he a r ha]
    exact ⟨(center_root_membership h ha).mp h1,hr⟩
  refine ⟨hb.injOn.mono inter_subset_right,?_⟩
  rintro r ⟨h1,h2⟩
  obtain ⟨a,ha,hr⟩ := center_of_root h2
  exact ⟨a,⟨(center_root_membership h hr).mpr h1,ha⟩,he a r hr⟩

/-- Count actual parameters, with no hypothesis about lifting or injectivity
of straightening. All periods dividing the displayed iterate are included. -/
theorem marked_center_count (h : WakeData α β m w) (hn : 0 < N) :
    (returnCountSet α β m w N).ncard = 2^(N-1) :=
  (marked_center_bijection h (Nat.mul_pos (Nat.succ_pos m) hn)).ncard_eq.trans
    (parabolic_count h hn)

theorem Seed.existence_criterion (h : Seed α β m w J) (hn : 0 < N) :
    (∀ n : ℕ, n ∣ N → ∀ D, IsComponent n D → ∀ d ∈ closure D,
      ∃! c, StraightensTo α β m w c d) ↔
    (∀ k : ℕ, k ∣ N → ∀ K, IsComponent k K → ¬ IsSatellite k K → ∀ a ∈ K,
      minimalPeriod (quadraticMap a) 0 = k → ∃ c, StraightensTo α β m w c a) := by
  rw [h.center_criterion hn, and_iff_left (marked_center_count h.wake hn).le]

theorem Seed.global_component_test (h : Seed α β m w J) :
    (∀ n D, IsComponent n D → ∀ d ∈ closure D, ∃! c, StraightensTo α β m w c d) ↔
    (∀ k K, IsComponent k K → ¬ IsSatellite k K → ∀ a ∈ K,
      minimalPeriod (quadraticMap a) 0 = k → ∃ c, StraightensTo α β m w c a) := by
  refine ⟨fun ht k K hk _ a ha _ => (ht k K hk a (subset_closure ha)).exists,?_⟩
  intro ht n D hD
  exact (h.existence_criterion (positive hD)).mpr (fun k _ => ht k) n dvd_rfl D hD

end LeanLibrary.Tuning
