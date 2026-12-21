module

public import LeanLibrary.ComplexDynamics.Tuning.Saturation

/-! Stability of a trapping disk for a continuous family and its use in a common conjugacy domain. -/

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

open Polynomial LeanLibrary.MarkedStraightening
variable {Y : ℂ → ℂ → ℂ}

theorem strict_disk (hf : HasDerivAt f a x) (hx : f x = x) (ha : ‖a‖ < 1)
    (hu : U ∈ 𝓝 x) : ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ U ∧
      MapsTo f (closedBall x r) (ball x r) := by
  have hb : ∀ᶠ z in 𝓝 x, ‖f z - x‖ ≤ (1+‖a‖)/2 * ‖z-x‖ := by
    filter_upwards [hf.isLittleO.bound (half_pos (sub_pos.mpr ha))] with z hz
    simp only [hx,smul_eq_mul] at hz
    have ht := norm_add_le (f z-x-(z-x)*a) ((z-x)*a)
    rw [sub_add_cancel,norm_mul] at ht
    nlinarith
  obtain ⟨r,hr,hd⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hu hb)
  refine ⟨r,hr,hd.trans inter_subset_left,fun z hz => ?_⟩
  rw [mem_ball,dist_eq_norm]
  have he := (hd hz).2
  rw [mem_closedBall,dist_eq_norm] at hz
  exact he.trans_lt ((mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (1+‖a‖)/2)).trans_lt
    (mul_lt_of_lt_one_left hr (by linarith)))

theorem cycle_filled (hn : 0 < n) (hp : IsPeriodicPt (quadraticMap d) n x) : x ∈ filled d := by
  rw [filled,mem_filledJuliaSet_iff,eval_quadraticPoly_eq_quadraticMap]
  apply ((Finset.range n).finite_toSet.image (fun i => (quadraticMap d)^[i] x)).isBounded.subset
  rintro _ ⟨j,rfl⟩
  exact ⟨j%n,Finset.mem_range.mpr (Nat.mod_lt j hn),hp.iterate_mod_apply j⟩

theorem joint_power (hf : Continuous (fun w : ℂ × ℂ => Y w.1 w.2)) (i : ℕ) :
    Continuous (fun w : ℂ × ℂ => (Y w.1)^[i] w.2) := by
  induction i with
  | zero => exact continuous_snd
  | succ i ih =>
    simp only [iterate_succ_apply']
    exact hf.comp (continuous_fst.prodMk ih)

theorem persist_compact (hf : Continuous (fun w : ℂ × ℂ => Y w.1 w.2))
    (hk : IsCompact K) (hu : IsOpen U) (hi : MapsTo (Y c) K U) :
    ∀ᶠ a in 𝓝 c, MapsTo (Y a) K U := by
  obtain ⟨V,W,hv,_,hc,hw,hi⟩ := generalized_tube_lemma (isCompact_singleton (x:=c)) hk
    (hu.preimage hf) (by rintro ⟨a,y⟩ ⟨ha,hy⟩; obtain rfl : a = c := ha; exact hi hy)
  filter_upwards [hv.mem_nhds (hc (mem_singleton _))] with a ha
  exact fun z hz => hi (show (a,z) ∈ V ×ˢ W from ⟨ha,hw hz⟩)

/-- Only the map at the base parameter must be holomorphic in the chosen
coordinates. In particular we may work in a *fixed* hybrid chart. -/
theorem persistent_trap (hf : Continuous (fun w : ℂ × ℂ => Y w.1 w.2))
    (hu : IsOpen U) (hi : filled d ⊆ U) (he : EqOn (Y c) (quadraticMap d) U)
    (ha : Attracts n d x) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in 𝓝 c, ∀ z ∈ ball x r, ∀ j, (Y a)^[j] z ∈ U := by
  have hp : IsPeriodicPt (quadraticMap d) n x := ha.period ▸ iterate_minimalPeriod
  have hj (i : ℕ) : ∀ᶠ z in 𝓝 x, (quadraticMap d)^[i] z ∈ U :=
    ((differentiable_quadraticMap d).continuous.iterate i).continuousAt.preimage_mem_nhds
      (hu.mem_nhds (hi (cycle_filled ha.pos (hp.apply_iterate i))))
  have hh : ∀ᶠ z in 𝓝 x, ∀ i ∈ Finset.range n, (quadraticMap d)^[i] z ∈ U :=
    (eventually_all_finset _).mpr fun i _ => hj i
  obtain ⟨r,hr,hb,hm⟩ := strict_disk (((differentiable_quadraticMap d).iterate n)
    x).hasDerivAt hp ha.attracting hh
  have heq {z} (hz : z ∈ closedBall x r) (i : ℕ) (hl : i ≤ n) :
      (Y c)^[i] z = (quadraticMap d)^[i] z := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply',iterate_succ_apply',ih (by omega)]
      exact he (hb hz i (Finset.mem_range.mpr hl))
  have hs : ∀ᶠ a in 𝓝 c, MapsTo ((Y a)^[n]) (closedBall x r) (ball x r) :=
    persist_compact (Y:=fun a => (Y a)^[n]) (joint_power hf n) (isCompact_closedBall _ _)
      isOpen_ball fun z hz => by rw [heq hz n le_rfl]; exact hm hz
  have ht : ∀ᶠ a in 𝓝 c, ∀ i ∈ Finset.range n, MapsTo ((Y a)^[i]) (closedBall x r) U := by
    refine (eventually_all_finset _).mpr fun i hi' =>
      persist_compact (Y:=fun a => (Y a)^[i]) (joint_power hf i) (isCompact_closedBall _ _)
        hu fun z hz => ?_
    rw [heq hz i (Finset.mem_range.mp hi').le]
    exact hb hz i hi'
  refine ⟨r,hr,?_⟩
  filter_upwards [hs,ht] with a hs ht z hz j
  have h := ht (j%n) (Finset.mem_range.mpr (Nat.mod_lt j ha.pos))
    ((hs.mono_right ball_subset_closedBall).iterate (j/n) (ball_subset_closedBall hz))
  rwa [← iterate_mul,← iterate_add_apply,add_comm,Nat.div_add_mod] at h

theorem trapped_in_chart (hH : Straightens f K d H) (hu : IsBounded U)
    (he : ∀ z ∈ U, H (f z) = quadraticMap d (H z)) (hx : ∀ j, f^[j] x ∈ U) :
    x ∈ K := by
  apply H.injective.mem_set_image.mp
  rw [hH.filled_image,filled,mem_filledJuliaSet_iff,eval_quadraticPoly_eq_quadraticMap]
  apply (hu.isCompact_closure.image H.continuous).isBounded.subset
  rintro _ ⟨j,rfl⟩
  refine ⟨_,subset_closure (hx j),?_⟩
  change H (f^[j] x) = (quadraticMap d)^[j] (H x)
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply',iterate_succ_apply',he _ (hx j),ih]

theorem common_trap (hf : Continuous (fun w : ℂ × ℂ => Y w.1 w.2))
    (hH : Straightens (Y c) K d H) (ha : Attracts n d x) (hu : IsOpen U) (hi : K ⊆ U) :
    ∃ V ∈ 𝓝 (H.symm x), IsOpen V ∧ V ⊆ K ∧
      ∀ᶠ a in 𝓝 c, ∀ {D t G}, Straightens (Y a) D t G →
        (∀ z ∈ U, G (Y a z) = quadraticMap t (G z)) → V ⊆ D := by
  obtain ⟨A,hA,hk,h⟩ := hH.conjugates
  have hc : IsCompact K := by
    have hh := (filled_compact d).image H.symm.continuous
    rwa [← hH.filled_image,image_image,show (fun z => H.symm (H z)) = id from funext H.symm_apply_apply,image_id] at hh
  obtain ⟨R,hR⟩ := hc.isBounded.subset_ball 0
  let W := (U ∩ A) ∩ ball 0 R
  have hw : IsOpen W := (hu.inter hA).inter isOpen_ball
  have hsub : K ⊆ W := subset_inter (subset_inter hi hk) hR
  let F := fun a => H ∘ Y a ∘ H.symm
  have hF : Continuous (fun w : ℂ × ℂ => F w.1 w.2) :=
    H.continuous.comp (hf.comp (continuous_fst.prodMk (H.symm.continuous.comp continuous_snd)))
  have he : EqOn (F c) (quadraticMap d) (H '' W) := by
    rintro _ ⟨z,hz,rfl⟩
    simpa [F] using h z hz.1.2
  obtain ⟨r,hr,ht⟩ := persistent_trap hF (H.isOpenMap _ hw)
    (hH.filled_image ▸ image_mono hsub) he ha
  have hl (a : ℂ) (ha' : ∀ z ∈ ball x r, ∀ j, (F a)^[j] z ∈ H '' W)
      {D t G} (hg : Straightens (Y a) D t G) (hg' : ∀ z ∈ W, G (Y a z) = quadraticMap t (G z)) :
      H ⁻¹' ball x r ⊆ D := by
    have hi' : Semiconj H (Y a) (F a) := fun z => by simp [F]
    intro z hz
    refine trapped_in_chart hg (isBounded_ball.subset inter_subset_right) hg' fun j => ?_
    exact H.injective.mem_set_image.mp (by rw [hi'.iterate_right j z]; exact ha' (H z) hz j)
  have ho : IsOpen (H ⁻¹' ball x r) := isOpen_ball.preimage H.continuous
  refine ⟨H ⁻¹' ball x r,ho.mem_nhds (by simp [hr]),ho,
    hl c ht.self_of_nhds hH (fun z hz => h z hz.1.2),?_⟩
  filter_upwards [ht] with a ha' D t G hg he'
  exact hl a ha' hg (fun z hz => he' z hz.1.1)

theorem inverse_analytic (hh : AnalyticAt ℂ (⇑H) x) : AnalyticAt ℂ (⇑H.symm) (H x) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have ht := H.symm.continuous.tendsto (H x)
  rw [H.symm_apply_apply] at ht
  filter_upwards [ht.eventually hh.eventually_analyticAt] with z hz
  have hn := (exists_injOn_nhds_iff_deriv_ne_zero hz).mp ⟨univ,univ_mem,H.injective.injOn⟩
  exact (HasDerivAt.of_local_left_inverse H.symm.continuous.continuousAt
    hz.differentiableAt.hasDerivAt hn (Eventually.of_forall H.apply_symm_apply)).differentiableAt

end LeanLibrary.Tuning
