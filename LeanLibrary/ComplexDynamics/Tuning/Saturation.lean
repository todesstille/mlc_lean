module

public import LeanLibrary.ComplexDynamics.Tuning.Labels

/-! The filled image is automatic for a conjugacy defined around the whole filled set. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.ExteriorLogarithm
open Polynomial LeanLibrary.ExternalUniformization LeanLibrary.MilnorGeometry
open LeanLibrary.MarkedStraightening LeanLibrary.DirectMotion LeanLibrary.CanonicalRays
open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

variable {c d t : ℂ} {n : ℕ}

open LeanLibrary.DiskRadical LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.FiniteBoundary

theorem exterior_escape {P : ℂ[X]} (hd : 2 ≤ P.natDegree) (E : Exterior K)
    (hi : ∀ z, P.eval z ∈ K ↔ z ∈ K) (hz : z ∉ K) :
    Tendsto (fun n : ℕ => (fun w => P.eval w)^[n] z) atTop (cobounded ℂ) := by
  let f := fun w => P.eval w
  have hh : MapsTo f Kᶜ Kᶜ := fun x hx => mt (hi x).mp hx
  obtain ⟨a,ha,he⟩ := E.power_invariant hi hd rfl
  have h (n : ℕ) : f^[n] z ∈ Kᶜ := hh.iterate n hz
  have hpow (n : ℕ) : ‖E.coord (f^[n] z)‖ = ‖E.coord z‖ ^ (P.natDegree ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hv := he _ (E.back (h n)).1
      rw [(E.back (h n)).2] at hv
      rw [iterate_succ_apply',pow_succ,pow_mul,← ih]
      rw [show E.coord (f (f^[n] z)) = _ from hv,norm_mul,ha,one_mul,norm_pow]
  have hv : Tendsto (fun n : ℕ => E.coord (f^[n] z)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero_norm (fun n => (hpow n).le) ?_,
      .of_forall fun n => (E.back (h n)).1.2⟩
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      (disk_lt (E.back hz).1)).comp (tendsto_pow_atTop_atTop_of_one_lt (by omega))
  exact (E.point_inf.comp hv).congr' (.of_forall fun n => (E.back (h n)).2)

/-- A completely invariant full continuum with at least two points is the
whole filled Julia set. This works for every polynomial of degree ≥ 2. -/
theorem full_invariant {P : ℂ[X]} (hd : 2 ≤ P.natDegree) (E : Exterior K)
    (hi : ∀ z, P.eval z ∈ K ↔ z ∈ K) : K = P.filledJuliaSet := by
  ext z
  have hh : MapsTo (fun w => P.eval w) K K := fun x hx => (hi x).mpr hx
  rw [mem_filledJuliaSet_iff]
  constructor
  · intro hz
    exact E.compact.isBounded.subset (range_subset_iff.mpr fun i => hh.iterate i hz)
  · intro hb
    by_contra hz
    have he := exterior_escape hd E hi hz
    rw [cobounded_eq_cocompact] at he
    obtain ⟨n,hn⟩ := (he.eventually hb.isCompact_closure.compl_mem_cocompact).exists
    exact hn (subset_closure (mem_range_self n))

theorem image_exterior (hc : c ∈ mandelbrotSet) (H : ℂ ≃ₜ ℂ) :
    Nonempty (Exterior (H '' filled c)) := by
  obtain ⟨g,hg⟩ := exterior_chart hc
  have ho : IsConnected (filled c)ᶜ := by
    rw [show (filled c)ᶜ = _ from Set.ext fun _ => outside_iff.symm]
    exact connected_exterior hg
  have hz := critical_filled hc
  obtain ⟨b,hb,hne⟩ := filled_other (P:=quadraticPoly c) (natDegree_quadraticPoly _).ge 0 hz
  exact exterior_of_full ((filled_compact c).image H.continuous)
    ((connected_filled hg).image _ H.continuous.continuousOn)
    (H.image_compl _ ▸ ho.image _ H.continuous.continuousOn)
    (mem_image_of_mem H hz) (mem_image_of_mem H hb) (H.injective.ne hne)

theorem reflection (he : ∀ᶠ z in 𝓝 (0:ℂ), H (quadraticMap c z) = quadraticMap d (H z)) :
    H 0 = 0 := by
  have hh := (continuous_neg.continuousAt (x:=(0:ℂ))).tendsto
  rw [neg_zero] at hh
  have hr : ∀ᶠ z in 𝓝[≠] (0:ℂ), H z = -H (-z) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds he,
      mem_nhdsWithin_of_mem_nhds (hh.eventually he)] with z hz h₁ h₂
    rw [show quadraticMap c (-z) = quadraticMap c z by simp [quadraticMap],h₁] at h₂
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel
      (show H z ^ 2 + d = H (-z) ^ 2 + d from h₂))).resolve_left (H.injective.ne
        (fun h => hz (show z = 0 by linear_combination h / 2)))
  have ht := tendsto_nhds_unique ((H.continuous.continuousWithinAt (x:=0) (s:={0}ᶜ)).tendsto.congr' hr)
    (((H.continuous.comp continuous_neg).neg.continuousWithinAt (x:=0) (s:={0}ᶜ)).tendsto)
  change H 0 = -H (-0) at ht
  rw [neg_zero] at ht
  linear_combination ht / 2

theorem germ_image (hc : c ∈ mandelbrotSet)
    (he : ∀ z ∈ filled c, ∀ᶠ x in 𝓝 z, H (quadraticMap c x) = quadraticMap d (H x)) :
    H '' filled c = filled d := by
  obtain ⟨E⟩ := image_exterior hc H
  have hp (z) : quadraticMap c z ∈ filled c ↔ z ∈ filled c := filled_iter_iff c z 1
  have hf (z) (hz : z ∈ filled c) := (he z hz).self_of_nhds
  apply full_invariant (P:=quadraticPoly d) (natDegree_quadraticPoly _).ge E
  intro w
  rw [eval_quadraticPoly]
  constructor
  · rintro ⟨z,hz,hzw⟩
    obtain ⟨x,rfl⟩ := quadratic_onto c z
    have hx := (hp x).mp hz
    rw [hf x hx] at hzw
    obtain h | h := sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel
      (show H x ^ 2 + d = w ^ 2 + d from hzw))
    · exact ⟨x,hx,h⟩
    have hy : -x ∈ filled c := (hp (-x)).mp (by simpa [quadraticMap] using hz)
    have h' := hf (-x) hy
    rw [show quadraticMap c (-x) = quadraticMap c x by simp [quadraticMap],hf x hx] at h'
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel
      (show H x ^ 2 + d = H (-x)^2 + d from h')) with heq | heq
    · have h0 : x = 0 := by linear_combination H.injective heq / 2
      rw [h0,reflection (he 0 (critical_filled hc))] at h
      exact ⟨0,critical_filled hc,by rw [reflection (he 0 (critical_filled hc))]; linear_combination -h⟩
    · exact ⟨-x,hy,neg_injective (heq.symm.trans h)⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,(hp z).mpr hz,hf _ hz⟩

/-- Relative to one true chart, only a conjugacy equation on a neighborhood
is needed for a second homeomorphism. -/
theorem germ_straightens (hc : c ∈ mandelbrotSet) (hH : Straightens f K c H)
    (he : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, G (f y) = quadraticMap d (G y)) : Straightens f K d G := by
  let L := H.symm.trans G
  have hh : ∀ z ∈ filled c, ∀ᶠ x in 𝓝 z, L (quadraticMap c x) = quadraticMap d (L x) := by
    obtain ⟨U,hu,hk,h⟩ := hH.conjugates
    rw [← hH.filled_image]
    rintro _ ⟨z,hz,rfl⟩
    have ht := H.symm.continuous.tendsto (H z)
    rw [H.symm_apply_apply] at ht
    filter_upwards [ht.eventually (hu.mem_nhds (hk hz)),ht.eventually (he z hz)] with y hy hh
    have heq := h _ hy
    rw [H.apply_symm_apply] at heq
    rw [← heq]
    simpa [L] using hh
  have heq := germ_image hc hh
  rw [← hH.filled_image,image_image,show (fun z => L (H z)) = ⇑G from funext fun _ => by simp [L]] at heq
  let U := {z | G (f z) = quadraticMap d (G z)}
  exact ⟨heq,interior U,isOpen_interior,fun z hz => mem_interior_iff_mem_nhds.mpr (he z hz),
    fun z hz => interior_subset hz⟩

end LeanLibrary.Tuning
