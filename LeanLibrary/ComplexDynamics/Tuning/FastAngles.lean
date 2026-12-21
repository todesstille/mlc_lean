module

public import LeanLibrary.ComplexDynamics.Tuning.RayRates

/-! Repeated directions on exponentially fast backward orbits. -/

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


theorem sample_shift (B : ℂ → ℂ) (D t : ℝ) (u : ℂ) (i j : ℕ) :
    raySample B D (rayDepth D t i) u j = raySample B D t u (i+j) := by
  simp only [raySample,rayDepth,pow_add,div_div]

/-- At fixed angular resolution, simultaneous fast approaches have bounded
multiplicity. Fixed finite offsets of the sampling times are allowed. -/
theorem fast_collision (hd : 2 ≤ D) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ {g B : ℂ → ℂ} {c x : ℂ} {t : ℝ} {U : ℕ → ℂ},
      ExteriorChart c g → diskLog g x B → 0 < t → (∀ n, ‖U n‖ = 1) →
      (∀ᶠ n : ℕ in atTop, (raySample B D t (U n) n).re ≤ -(ε*n)) →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ i j : Fin N, i ≠ j ∧
        dist (U (n+i.val)) (U (n+j.val)) ≤ δ := by
  obtain ⟨N,hN,hbnd⟩ := ray_rate_bound hd (half_pos hε)
  refine ⟨N,hN,?_⟩
  intro g B c x t U h hb ht hu hfast δ hδ
  have ht' := tendsto_nhdsWithin_iff.mp (rayDepth_limit hd ht) |>.1
  obtain ⟨k,hk,hk'⟩ := (((ht'.mul_const (2*D)).eventually
    (gt_mem_nhds (by simp : (0:ℝ)*(2*D)<1))).and
    (((ht'.const_mul 8).mul_const D).eventually
    (gt_mem_nhds (by simpa using hδ : 8*(0:ℝ)*D < δ)))).exists
  have ht₀ := rayDepth_pos hd ht k
  have hr := hbnd h hb ht₀ hk
  have hh (i : Fin N) : ∀ᶠ n : ℕ in atTop,
      (raySample B D (rayDepth D t k) (U (k+n+i.val)) n).re ≤ -(ε/2*n) := by
    have hs : Tendsto (fun n : ℕ => k+n+i.val) atTop atTop :=
      tendsto_atTop_mono (fun n => by dsimp; omega) (tendsto_id (α := ℕ))
    filter_upwards [hs.eventually hfast, (tendsto_natCast_atTop_atTop.const_mul_atTop
      (half_pos hε)).eventually (eventually_gt_atTop (i.val*rayStepBound D))] with n hn hn'
    have hstep := sample_bound h hb (hu (k+n+i.val)) hd ht₀ hk n i.val
    rw [sample_shift,sample_shift,← Nat.add_assoc] at hstep
    rw [sample_shift]
    have hlow := (abs_le.mp ((Complex.abs_re_le_norm _).trans hstep)).1
    rw [sub_re] at hlow
    push_cast at hn
    nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) (k+i.val))]
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hr.and (eventually_all.mpr hh))
  filter_upwards [eventually_ge_atTop (k+a)] with n hn
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
  obtain ⟨hr',hh'⟩ := ha b (by omega)
  by_contra! hsep
  obtain ⟨i,hi⟩ := hr' (fun i => U (k+b+i.val)) (fun _ => hu _)
    (fun i j hij => hk'.trans (hsep i j hij))
  exact hi.not_ge (hh' i)

theorem backward_iter {α : Type} {f : α → α} {Y : ℕ → α}
    (he : ∀ n, f (Y (n+1)) = Y n) (n i : ℕ) :
    f^[i] (Y (n+i)) = Y n := by
  induction i with
  | zero => rfl
  | succ i ih => rw [← Nat.add_assoc,iterate_succ_apply,he,ih]

private theorem repeated_period {α : Type} {f : α → α} {x : α}
    (hi : i < j) (hj : j ≤ N) (he : f^[i] x = f^[j] x) :
    IsPeriodicPt f N.factorial (f^[N] x) := by
  have hh : IsPeriodicPt f (j-i) (f^[i] x) := by
    change f^[j-i] (f^[i] x) = _
    rw [← iterate_add_apply,Nat.sub_add_cancel hi.le,← he]
  obtain ⟨l,hl⟩ := Nat.dvd_factorial (show 0 < j-i by omega) (by omega : j-i ≤ N)
  have ht := (hh.mul_const l).apply_iterate (N-i)
  rwa [← hl,← iterate_add_apply,Nat.sub_add_cancel (by omega : i ≤ N)] at ht

private theorem close_repeat {f : ℂ → ℂ} (hf : Continuous f)
    (he : ∀ n, f (U (n+1)) = U n)
    (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ i j : Fin N, i ≠ j ∧
        dist (U (n+i.val)) (U (n+j.val)) ≤ δ)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hl : Tendsto (fun n => U (φ n + N)) atTop (𝓝 v)) :
    IsPeriodicPt f N.factorial (f^[N] v) := by
  let V (i : Fin N) := f^[N-i.val] v
  have hv (i : Fin N) : Tendsto (fun n => U (φ n + i.val)) atTop (𝓝 (V i)) := by
    refine ((hf.iterate (N-i.val)).continuousAt.tendsto.comp hl).congr fun n => ?_
    have h := backward_iter he (φ n + i.val) (N-i.val)
    rwa [Nat.add_assoc,Nat.add_sub_of_le i.isLt.le] at h
  by_cases h : Injective V
  · have hδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j : Fin N, i ≠ j → δ < dist (V i) (V j) := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hij : i = j
      · exact .of_forall fun _ h => False.elim (h hij)
      exact (eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (dist_pos.mpr (h.ne hij)))).mono (fun _ hd _ => hd)
    obtain ⟨δ,hδ,hsep⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and hδ).exists
    have hu : ∀ᶠ n in atTop, ∀ i j : Fin N, i ≠ j →
        δ < dist (U (φ n+i.val)) (U (φ n+j.val)) := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hij : i = j
      · exact .of_forall fun _ h => False.elim (h hij)
      exact (((hv i).dist (hv j)).eventually (lt_mem_nhds (hsep i j hij))).mono
        (fun _ hd _ => hd)
    obtain ⟨n,⟨i,j,hij,hd⟩,hs⟩ := ((hφ.eventually (hc δ hδ)).and hu).exists
    exact False.elim ((hs i j hij).not_ge hd)
  · unfold Injective at h
    push Not at h
    obtain ⟨i,j,hij,hne⟩ := h
    have hne' := Fin.val_ne_of_ne hne
    rcases lt_or_gt_of_ne hne' with h|h
    · exact repeated_period (by omega : N-j.val < N-i.val) (by omega) hij.symm
    · exact repeated_period (by omega : N-i.val < N-j.val) (by omega) hij

theorem backward_recurrence {f : ℂ → ℂ} (hf : Continuous f)
    (hu : ∀ n, ‖U n‖ = 1) (he : ∀ n, f (U (n+1)) = U n)
    (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ i j : Fin N, i ≠ j ∧
        dist (U (n+i.val)) (U (n+j.val)) ≤ δ) :
    Tendsto (fun n => f^[N.factorial] (U n) - U n) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨v,_,φ,hφ,hv⟩ := (isCompact_sphere (0:ℂ) 1).tendsto_subseq
    (fun n => mem_sphere_zero_iff_norm.mpr (hu (s n + N)))
  have hp := close_repeat hf he hc (hs.comp hφ.tendsto_atTop) hv
  have hl : Tendsto (fun n => U (s (φ n))) atTop (𝓝 (f^[N] v)) :=
    ((hf.iterate N).continuousAt.tendsto.comp hv).congr (fun _ => backward_iter he _ _)
  have ht := ((hf.iterate N.factorial).continuousAt.tendsto.comp hl).sub hl
  rw [hp.eq,sub_self] at ht
  exact ⟨φ,ht⟩

end LeanLibrary.Tuning
