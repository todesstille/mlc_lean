module

public import LeanLibrary.ComplexDynamics.Tuning.RootSamples
public import LeanLibrary.ComplexDynamics.Tuning.PeriodicWindows

/-! Counting all formal parabolic periods on the entire marked locus. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.MarkedWake LeanLibrary.MilnorGeometry LeanLibrary.SatelliteNesting
open LeanLibrary.ParabolicRoots LeanLibrary.WakeBoundary LeanLibrary.ReturnLocus
open LeanLibrary.DynamicalRays LeanLibrary.PeriodicParameterPair LeanLibrary.ParameterRays
open LeanLibrary.PeriodicParameterLanding LeanLibrary.RayExceptions LeanLibrary.FiniteExceptions
open LeanLibrary.ParabolicAccessPeriod LeanLibrary.CenterRootBijection LeanLibrary.ClosedWake
open LeanLibrary.RayBudget LeanLibrary.ParameterFibers LeanLibrary.ExternalEscape
open LeanLibrary.PrimitiveDynamicAccess

variable {c w u : ℂ} {m n j N : ℕ} {α β : ℝ} {J : Set ℂ}

theorem beyond_cardioid (h : WakeData α β m w) (hc : c ∈ openWake α β w) :
    c ≠ 1/4 := by
  rintro rfl
  exact wake_misses_cardioid h (closed_cardioid_image.subset
    ⟨1,mem_closedBall_zero_iff.mpr (norm_one.le),at_cusp⟩) hc

theorem return_not_cusp (h : WakeData α β m w) (hc : c ∈ returnLocus α β m w) :
    c ≠ 1/4 := by
  rcases (return_locus_iff h).mp hc with rfl|hs
  · exact nontrivial_root (root_portrait h).1 (wake_long h)
  exact beyond_cardioid h hs.1

theorem return_angle_iff (h : WakeData α β m w) (hn : 0 < N)
    (hu : periodicDirection ((m+1)*N) u) (hl : ParameterLands u c) :
    u ∈ returnAngles α β m N ↔ c ∈ returnLocus α β m w := by
  have ht := Nat.mul_pos (Nat.succ_pos m) hn
  have ha : u ∈ parameterAccess c := ⟨hl,_,ht,hu⟩
  by_cases hw : c = w
  · subst c
    rw [root_access h] at ha
    exact iff_of_true (edges_return h ha) (return_locus_compact h).2.2
  obtain ⟨_,_,n,_,J,hJ,_⟩ := landing_parabolic ht hu hl
  have hp := hJ.2.2
  have he (ho : c ∈ openWake α β w) : 1 < n := by
    have hh := parabolic_positive hp
    by_contra! hle
    rw [show n = 1 by omega] at hp
    exact beyond_cardioid h ho (one_cusp hp)
  constructor
  · intro hm
    have hh : u ∉ ({direction α,direction β} : Set ℂ) := by
      rw [← root_access h]
      exact fun he => hw (parameter_landing_unique hl he.1)
    have hv := interior_orbit h hn hm hh
    have hi : u ∈ openWindows α β m := by simpa [squareIter] using hv 0
    have hW := gap_lands_in_wake h (parabolic_in_set hp) hl (open_subset_gap h hi)
    rw [wake_formula h] at hW
    have ho := (hW.resolve_left hw).2
    exact (root_sample_test h ho hp (he ho) ha).mpr hv
  · intro hs
    have ho := (((return_locus_iff h).mp hs).resolve_left hw).1
    exact ⟨hu,fun j => open_subset_windows ((root_sample_test h ho hp (he ho) ha).mp hs j)⟩

open scoped Classical in
def returnRoots (α β : ℝ) (m : ℕ) (w : ℂ) (N : ℕ) :=
  (rootGrid ((m+1)*N)).filter (· ∈ returnLocus α β m w)

theorem roots_as_set (hn : 0 < N) :
    (↑(returnRoots α β m w N) : Set ℂ) =
    returnLocus α β m w ∩ exceptionSet ((m+1)*N) := by
  ext
  simp [returnRoots,rootGrid,(milnor_count (Nat.mul_pos (Nat.succ_pos m) hn)).1,and_comm]

open scoped Classical in
theorem angular_partition (h : WakeData α β m w) (hn : 0 < N) :
    (↑((returnRoots α β m w N).biUnion (gridFiber ((m+1)*N))) : Set ℂ) =
    returnAngles α β m N := by
  have ht := Nat.mul_pos (Nat.succ_pos m) hn
  ext u
  rw [Finset.mem_coe, Finset.mem_biUnion]
  constructor
  · rintro ⟨c,hc,hu⟩
    obtain ⟨hp,hl⟩ := (mem_grid_fiber ht).mp hu
    exact (return_angle_iff h hn hp hl).mpr (Finset.mem_filter.mp hc).2
  · intro hu
    obtain ⟨c,hl,_⟩ := periodic_parameter_landing ht hu.1
    obtain ⟨_,_,n,hd,J,hJ,_⟩ := landing_parabolic ht hu.1 hl
    exact ⟨c,Finset.mem_filter.mpr ⟨(mem_root_grid ht).mpr ⟨n,hJ.2.2,hd⟩,
      (return_angle_iff h hn hu.1 hl).mp hu⟩,(mem_grid_fiber ht).mpr ⟨hu.1,hl⟩⟩

/-- Formal parabolic periods dividing the product, counted once each.
The seed is included and contributes the two constant words. -/
theorem parabolic_count (h : WakeData α β m w) (hn : 0 < N) :
    (returnLocus α β m w ∩ exceptionSet ((m+1)*N)).ncard = 2^(N-1) := by
  classical
  have ht := Nat.mul_pos (Nat.succ_pos m) hn
  have hb : (↑(returnRoots α β m w N) : Set ℂ) ⊆ ↑(rootGrid ((m+1)*N)) :=
    fun _ hu => (Finset.mem_filter.mp hu).1
  have he := angular_count h hn
  rw [← angular_partition h hn,Set.ncard_coe_finset,
    Finset.card_biUnion (s:=returnRoots α β m w N) (t:=gridFiber ((m+1)*N))
      (fun a ha b hb' he => disjoint_fibers ht (hb ha) (hb hb') he)] at he
  have hp : TwoAccessUpTo ((m+1)*N) := fun _ hk _ => primitive_dynamic_access hk
  have hh (c : ℂ) (hc : c ∈ returnRoots α β m w N) :
      (gridFiber ((m+1)*N) c).card = 2 :=
    exact_budget ht hp (hb hc) (return_not_cusp h (Finset.mem_filter.mp hc).2)
  rw [Finset.sum_congr rfl hh,Finset.sum_const,smul_eq_mul] at he
  rw [← roots_as_set hn, Set.ncard_coe_finset]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
  rw [he, ← pow_succ, Nat.sub_add_cancel hn]

end LeanLibrary.Tuning
